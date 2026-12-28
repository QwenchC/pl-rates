import Family.LastBand
import Family.FirstBand
/-! One fixed scalar instance realizes every step of each outer branch. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable {p ℓ β s t : ℝ}

namespace Scalar
def objective (hs : |s| ≤ 1) (t : ℝ) : Split ℝ where
  f := {
    f x := s/2*‖x‖^2
    g x := s • x
    grad x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert ((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.const_mul (s/2)) using 1
      all_goals try rfl
      ext
      simp
      ring
    lip x y := by
      rw [← smul_sub, norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs }
  D := univ
  r x := (t-s)/2*x^2

variable (hs : |s| ≤ 1)
lemma value (t x : ℝ) : (objective hs t).F x=t/2*x^2 := by
  simp [Split.F,objective]
  ring

lemma data (hp : 0 < p) (ht : p ≤ t) (hst : s ≤ t) (hl : ℓ ≤ s) :
    (objective hs t).Data p ℓ := by
  have h0 := hp.trans_le ht
  have hst' := sub_nonneg.mpr hst
  refine ⟨hp,?_,?_,?_,?_,?_⟩
  · intro x y
    simp [objective,Real.norm_eq_abs]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (y-x))]
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [objective,smul_eq_mul]
    have h := mul_nonneg hst' (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)))
    rw [show b=1-a by linarith] at h ⊢
    linarith only [h]
  · simp only [Split.epi,objective,mem_univ,true_and]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · intro x _
    rw [value]
    positivity
  · intro x _ v hv
    have he : v=(t-s)*x := by
      have hsub (u : ℝ) : 0 ≤ ((t-s)*x-v)*u := by
        apply along_line (C:=(t-s)/2*u^2)
        intro q _ _
        have a := hv (x+q*u) (mem_univ _)
        simp [objective] at a
        linarith only [a]
      linarith only [hsub 1,hsub (-1)]
    rw [value,he]
    simp [objective]
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg h0.le (sq_nonneg x))]

lemma step (hb : 0 < β) (hst : s ≤ t) (x : ℝ) :
    (objective hs t).Update β x ((β-s)/(β+t-s)*x) := by
  have hk : 0 < β+t-s := by linarith
  let y := (β-s)/(β+t-s)*x
  have he : β • (x-y)-(objective hs t).f.g x=(t-s)*y := by
    simp only [objective,smul_eq_mul,y]
    field_simp
    ring
  apply Split.Update.of_sub hb.le (mem_univ _) (mem_univ _)
  rw [he]
  intro z _
  change (t-s)/2*y^2+⟪(t-s)*y,z-y⟫ ≤ (t-s)/2*z^2
  simp
  linarith only [mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg (z-y))]

include hs in
theorem model (hp : 0 < p) (ht : p ≤ t) (hst : s ≤ t) (hl : ℓ ≤ s) :
    ∃ A : Split ℝ, A.Data p ℓ ∧ A.F 0=0 ∧ 0 < A.F 1 ∧
      ∀ β, 0 < β → ∀ x, ∃ y, A.Update β x y ∧
        A.F y=((β-s)/(β+t-s))^2*A.F x := by
  refine ⟨objective hs t,data hs hp ht hst hl,by simp [value],?_,?_⟩
  · rw [value]
    have h := hp.trans_le ht
    positivity
  intro β hb x
  refine ⟨_,step hs hb hst x,?_⟩
  rw [value,value]
  ring

end Scalar

def SharpBand (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ : ℝ) (S : Set ℝ) (R : ℝ → ℝ) : Prop :=
  (∀ (A : Split E), A.Data p ℓ → ∀ β ∈ S, ∀ x y, A.Update β x y → A.F y ≤ R β*A.F x) ∧
    ∃ A : Split ℝ, A.Data p ℓ ∧ A.F 0=0 ∧ 0 < A.F 1 ∧
      ∀ β ∈ S, ∀ x, ∃ y, A.Update β x y ∧ A.F y=R β*A.F x

theorem first_sharp (hp : 0 < p) (hl : -1 ≤ ℓ) (hl' : ℓ ≤ 1) (hlp : ℓ ≤ p) :
    SharpBand (E:=E) p ℓ {β | 0 < β ∧ 0 < β-ℓ ∧ 1-β ≤ (β-ℓ)*(2*β-1)}
      (fun β => ((β-ℓ)/(β-ℓ+p))^2) := by
  constructor
  · rintro A H β ⟨hb,hb',hh⟩ x y h
    exact h.first_band H hb hl' hb' hh
  obtain ⟨A,H,ha,hb,hc⟩ := Scalar.model (abs_le.mpr ⟨hl,hl'⟩) hp le_rfl hlp le_rfl
  refine ⟨A,H,ha,hb,?_⟩
  intro β hh x
  dsimp only
  rw [show β-ℓ+p=β+p-ℓ by ring]
  exact hc β hh.1 x

theorem last_sharp (hp : 0 < p) (hp' : p ≤ 1) (hl : ℓ ≤ 1) :
    SharpBand (E:=E) p ℓ {β | 0 < β ∧ β < 1 ∧ (β ≤ 1/2 ∨
        (2*β-1)*(β-ℓ-ℓ*(1-β)) ≤ 2*p*(1-β)^2)}
      (fun β => ((1-β)/β)^2) := by
  constructor
  · rintro A H β ⟨hb,hb',hh⟩ x y h
    exact h.last_band H hb hl hb' hh
  obtain ⟨A,H,ha,hb,hc⟩ := Scalar.model (s:=1) (by norm_num) hp hp' le_rfl hl
  refine ⟨A,H,ha,hb,?_⟩
  intro β hh x
  have ht : ((1-β)/β)^2=((β-1)/(β+1-1))^2 := by
    rw [add_sub_cancel_right,← neg_sub β 1,neg_div,neg_sq]
  dsimp only
  rw [ht]
  exact hc β hh.1 x

namespace SharpBand
variable {S : Set ℝ} {R : ℝ → ℝ}

theorem iterate (h : SharpBand E p ℓ S R) (hr : ∀ t ∈ S, 0 ≤ R t)
    (b : ℕ → ℝ) (hb : ∀ i, b i ∈ S) :
    (∀ A : Split E, A.Data p ℓ → ∀ x : ℕ → E, (∀ i, A.Update (b i) (x i) (x (i+1))) →
      ∀ N : ℕ, A.F (x N) ≤ (∏ i ∈ Finset.range N, R (b i))*A.F (x 0)) ∧
    (∃ (A : Split ℝ) (x : ℕ → ℝ), A.Data p ℓ ∧ A.F 0=0 ∧ 0 < A.F (x 0) ∧
      (∀ i, A.Update (b i) (x i) (x (i+1))) ∧
      ∀ N : ℕ, A.F (x N) = (∏ i ∈ Finset.range N, R (b i))*A.F (x 0)) := by
  constructor
  · intro A H x hx N
    induction N with
    | zero => simp
    | succ n ih =>
      refine (h.1 A H _ (hb n) _ _ (hx n)).trans ?_
      rw [Finset.prod_range_succ,mul_comm _ (R (b n)),mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (hr _ (hb n))
  obtain ⟨A,H,ha,hb',hc⟩ := h.2
  choose step hs ht using fun i => hc (b i) (hb i)
  let x : ℕ → ℝ := Nat.rec 1 step
  refine ⟨A,x,H,ha,hb',fun i => hs i (x i),?_⟩
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    calc
      _ = R (b n)*A.F (x n) := ht n (x n)
      _ = _ := by rw [ih,Finset.prod_range_succ,mul_comm _ (R (b n)),mul_assoc]

end SharpBand
#print axioms first_sharp
#print axioms last_sharp
#print axioms SharpBand.iterate
end PL01.Family.PG
