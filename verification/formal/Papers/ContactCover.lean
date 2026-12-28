import Papers.ContactTile
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable {i j : ℤ}

def step (j : ℤ) := L^j*B.A
def alt (j : ℤ) := (-1:ℝ)^j

lemma alt_abs (i : ℤ) : |alt i|=1 := by simp [alt,abs_zpow]
lemma alt_sq (i : ℤ) : alt i^2=1 := by rw [← sq_abs,alt_abs,one_pow]
lemma alt_succ (i : ℤ) : alt (i+1)= -alt i := by
  simp [alt,zpow_add₀ (by norm_num : (-1:ℝ)≠0)]

lemma order : StrictMono B.step := fun _ _ h =>
  mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ B.hl h) B.ap

lemma step_pos (i : ℤ) : 0<B.step i := mul_pos (zpow_pos B.lp _) B.ap
lemma next (i : ℤ) : B.step (i+1)=L^i*(L*B.A) := by
  rw [step,zpow_add₀ B.lp.ne',zpow_one,mul_assoc]

lemma cover (ht : 0<t) : ∃ i, t∈Ico (B.step i) (B.step (i+1)) := by
  obtain ⟨i,h1,h2⟩ := exists_mem_Ico_zpow (div_pos ht B.ap) B.hl
  exact ⟨i,(le_div_iff₀ B.ap).mp h1,(div_lt_iff₀ B.ap).mp h2⟩

def pick (t : ℝ) : ℤ := if h : 0<t then (B.cover h).choose else 0

lemma selected (ht : 0<t) : t∈Ico (B.step (B.pick t)) (B.step (B.pick t+1)) := by
  rw [pick,dite_eq_left ht]
  exact (B.cover ht).choose_spec

lemma unique (h : t∈Ico (B.step i) (B.step (i+1))) : B.pick t=i := by
  have ht := B.selected ((B.step_pos i).trans_le h.1)
  apply le_antisymm
  · by_contra! ha
    exact h.2.not_ge ((B.order.monotone (show i+1≤B.pick t by omega)).trans ht.1)
  by_contra! hb
  exact ht.2.not_ge ((B.order.monotone (show B.pick t+1≤ i by omega)).trans h.1)

include B in
lemma cp (i : ℤ) : 0<L^i := zpow_pos B.lp _

lemma scaled (h : t∈Icc (B.step i) (B.step (i+1))) : t/L^i∈Icc B.A (L*B.A) := by
  rw [B.next] at h
  exact ⟨(le_div_iff₀ (B.cp _)).mpr (by rw [mul_comm];exact h.1),
    (div_le_iff₀ (B.cp _)).mpr (by rw [mul_comm];exact h.2)⟩

def positive (t : ℝ) : Node :=
  (B.tile (t/L^(B.pick t))).scale (L^(B.pick t)) (alt (B.pick t))

lemma right_open (h : t∈Ico (B.step i) (B.step (i+1))) :
    B.positive t=(B.tile (t/L^i)).scale (L^i) (alt i) := by
  rw [positive,B.unique h]

lemma represent (h : t∈Icc (B.step i) (B.step (i+1))) :
    B.positive t=(B.tile (t/L^i)).scale (L^i) (alt i) := by
  rcases h.2.eq_or_lt with e|e
  · subst t
    have hv : B.step (i+1)∈Ico (B.step (i+1)) (B.step (i+1+1)) :=
      ⟨le_rfl,B.order (by omega)⟩
    have he : B.step (i+1)/L^(i+1)=B.A := mul_div_cancel_left₀ B.A (B.cp _).ne'
    rw [B.right_open hv,he,alt_succ,B.next,mul_div_cancel_left₀ _ (B.cp _).ne',
      B.tile_last,Node.mul,zpow_add₀ B.lp.ne',zpow_one,mul_neg_one]
  exact B.right_open ⟨h.1,e⟩
end Seed
end PL01.Family.PG.Transfer
