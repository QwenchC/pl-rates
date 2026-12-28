import Family.IWeights
/-! An implementable algorithm using only the past gradients. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {ρ d c p : ℝ} {i n : ℕ} {F : Smooth E} {G : E}

structure State (E : Type*) where
  i : ℕ
  pos : E
  prev : E

def update (ρ : ℝ) (n : ℕ) (S : State E) (a : ℝ × E) : State E :=
  let U := S.prev+head ρ S.i • a.2
  ⟨S.i+1,advance S.pos a.2 U (decay ρ (S.i+1)) (coeff ρ n (S.i+1)),U⟩

def scheme (ρ : ℝ) (n : ℕ) : Alg E := fun l =>
  (l.foldl (update ρ n) (⟨0,0,0⟩ : State E)).pos

def run (F : Smooth E) (ρ : ℝ) (n i : ℕ) :=
  (play F (scheme ρ n) i).foldl (update ρ n) (⟨0,0,0⟩ : State E)

lemma run_pos (F : Smooth E) (ρ : ℝ) (n i : ℕ) :
    (run F ρ n i).pos = query F (scheme ρ n) i := rfl

lemma run_succ (F : Smooth E) (ρ : ℝ) (n i : ℕ) :
    run F ρ n (i+1) = update ρ n (run F ρ n i) (response F (run F ρ n i).pos) := by
  simp only [run,play,List.foldl_append,List.foldl_cons,List.foldl_nil,scheme]

lemma run_idx (F : Smooth E) (ρ : ℝ) (n i : ℕ) : (run F ρ n i).i=i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run_succ];simp only [update,ih]

lemma run_step (F : Smooth E) (ρ : ℝ) (n i : ℕ) :
    (run F ρ n (i+1)).prev=(run F ρ n i).prev+head ρ i • F.g (run F ρ n i).pos ∧
    (run F ρ n (i+1)).pos=advance (run F ρ n i).pos (F.g (run F ρ n i).pos)
       (run F ρ n (i+1)).prev (decay ρ (i+1)) (coeff ρ n (i+1)) := by
  simp only [run_succ,update,response,run_idx,and_self]

def Holds (F : Smooth E) (ρ : ℝ) (n i : ℕ) :=
  Bound F (run F ρ n i).pos (run F ρ n i).prev (decay ρ i) (head ρ i)
    (1/2) (1/(2*head ρ i)) ρ (total ρ i) (F.f 0)

lemma invariant (H : Strong F 0) (hr : 0 < ρ) (hd : 0 < decay ρ i) (hi : i ≤ n) :
    Holds F ρ n i := by
  induction i with
  | zero =>
    have hc : (head ρ 0)^2=1/2 := by
      rw [head,ite_eq_left rfl]
      simpa [decay] using (edge_data hd (decay_le hr _)).2.2
    have hb := begin_bound F 0 ρ (1/(2*head ρ 0)) hc
    unfold Holds
    rw [show decay ρ 0=1 by simp [decay]]
    exact hb
  | succ i ih =>
    have hi' := Nat.le_succ i
    have hp := hd.trans_le (decay_mono hr hi')
    obtain ⟨hc,hl⟩ := head_data hr hp
    obtain ⟨hu,he⟩ := run_step F ρ n i
    rw [coeff,ite_eq_right (by omega : i+1 ≠ n+1)] at he
    have ht := ih hp (by omega)
    unfold Holds at ht ⊢
    rw [total]
    refine ht.step H hr (total_nn hr hp) hc hu he ?_ (decay_mono hr hi') ?_
    · rw [head,ite_eq_right (Nat.succ_ne_zero _),(core_data hd (decay_le hr _)).2.2]
      norm_num
    · rw [show head ρ (i+1)=core (decay ρ (i+1)) by simp [head],decay_diff]
      have hj := (right_charge hd (decay_le hr _)).1
      linarith only [mul_le_mul_of_nonneg_left hl hr.le,mul_le_mul_of_nonneg_left hj hr.le]

theorem final_fence (H : Strong F 0) (hr : 0 < ρ) (hd : 0 < decay ρ (n+1)) :
    ∃ U, Fence F (query F (scheme ρ n) (n+1)) U (decay ρ (n+1)) ρ
      (total ρ (n+1)+edge (decay ρ (n+1))) (F.f 0) := by
  have hi := Nat.le_succ n
  have hp := hd.trans_le (decay_mono hr hi)
  obtain ⟨hc,hl⟩ := head_data hr hp
  obtain ⟨hu,he⟩ := run_step F ρ n n
  rw [coeff,ite_eq_left rfl] at he
  have ht := invariant H hr hp le_rfl
  unfold Holds at ht
  obtain ⟨_,hm,hq⟩ := edge_data hd (decay_le hr _)
  have hj := (right_charge hd (decay_le hr _)).2
  have hb := ht.step (b:=0) (u':=0) H hr (total_nn hr hp) hc hu he (by simpa using hq)
    (decay_mono hr hi) (by
      rw [decay_diff]
      linarith only [mul_le_mul_of_nonneg_left hl hr.le,mul_le_mul_of_nonneg_left hj hr.le])
  exact ⟨_,hb.finish H hr (total_nn hr hd) hm hd⟩

theorem guarantee (H : Strong F 0) (hpl : PL F p) (hp : 0 < p) (h₀ : 0 ≤ F.f 0)
    (hr : 0 < ρ) (hd : 0 < decay ρ (n+1)) :
    F.f (query F (scheme ρ n) (n+1)) ≤
      share (price p (decay ρ (n+1)) ρ (mass n))*F.f 0 := by
  have hm := mass_pos n
  have hc := cost_bound hr hd
  have hc' := hm.trans_le hc
  obtain ⟨U,h⟩ := final_fence H hr hd
  have hk := h.cap hp hd hr hc' hpl
  have h₁ := price_pos hp hd hr hc'
  have h₂ := price_pos hp hd hr hm
  have h₃ := price_mono hp hd hr hm hc
  have hu : F.f (query F (scheme ρ n) (n+1)) ≤ F.f 0 := by
    by_contra! hlt
    linarith only [hlt,h₀,hk,mul_neg_of_pos_of_neg h₁ (sub_neg.mpr hlt)]
  unfold share
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hk,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hu)]
