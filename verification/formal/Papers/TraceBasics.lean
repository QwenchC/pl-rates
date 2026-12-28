import Papers.Most
import Papers.Retime
/-! Quantities on the reparameterized time interval. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
namespace Trace
variable (H : Trace P δ)

def I := Icc (0:ℝ) H.S
def J := Ioo (0:ℝ) H.S
def τ (s : ℝ) := (H.e s).1
def β (i : ι) (s : ℝ) := (H.e s).2.1 i
def B (s : ℝ) := amount (H.e s).2.1
def U (s : ℝ) := (H.e s).2.2
def W (s : ℝ) := profit (H.U s)
def Y (s : ℝ) := H.X (H.τ s)
def N (i : ι) (s : ℝ) := P.normal i (H.Y s)
def G (i : ι) (s : ℝ) := P.slack i (H.τ s) (H.Y s)-δ
def V (s : ℝ) := direction (H.U s)
def R (s : ℝ) := ‖H.U s‖

lemma beg : 0 ∈ H.I := left_mem_Icc.mpr H.hs.le
lemma last : H.S ∈ H.I := right_mem_Icc.mpr H.hs.le
lemma incl : H.J ⊆ H.I := Ioo_subset_Icc_self
lemma τ0 : H.τ 0=0 := H.left
lemma τT : H.τ H.S=P.T := H.right
lemma Y0 : H.Y 0=P.x := by rw [Y,H.τ0,H.route.1]
lemma YT : H.Y H.S=P.y := by rw [Y,H.τT,H.route.2.1]
lemma pay (hs : s ∈ H.I) : H.τ s+H.B s=s := H.clock _ hs
lemma range (hs : s ∈ H.I) : H.τ s ∈ Icc (0:ℝ) P.T :=
  ⟨(H.law _ hs _ hs le_rfl).start,(H.law _ hs _ hs le_rfl).stop⟩
lemma pin (hs : s ∈ H.I) (i : ι) : H.G i s ≤ 0 :=
  sub_nonpos.mpr (H.route.2.2.2 i _ (H.range hs))
lemma increasing : MonotoneOn H.τ H.I := fun _ hs _ ht h => (H.law _ hs _ ht h).time
lemma accumulates : MonotoneOn H.B H.I := fun _ hs _ ht h => (H.law _ hs _ ht h).sum_up
lemma rises (i : ι) : MonotoneOn (H.β i) H.I :=
  fun _ hs _ ht h => (H.law _ hs _ ht h).grow i
lemma sec (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) :
    ‖H.Y t-H.Y s‖ ≤ H.τ t-H.τ s := by
  have h := H.route.2.2.1 _ (H.range hs) _ (H.range ht)
  rw [abs_of_nonneg (sub_nonneg.mpr (H.increasing hs ht hst))] at h;exact h

omit [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma lip {D : Type*} [NormedAddCommGroup D] {f : ℝ → D} {S : Set ℝ} {C : ℝ}
    (hn : 0 ≤ C) (h : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → ‖f t-f s‖ ≤ C*(t-s)) :
    LipschitzOnWith ⟨C,hn⟩ f S := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro t ht s hs
  rcases le_total s t with hst|hst
  · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)];exact h _ hs _ ht hst
  rw [norm_sub_rev,norm_sub_rev t,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)]
  exact h _ ht _ hs hst

lemma ltau : LipschitzOnWith 1 H.τ H.I := by
  apply lip zero_le_one
  intro s hs t ht hst
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (H.increasing hs ht hst))]
  linarith only [H.pay hs,H.pay ht,H.accumulates hs ht hst]
lemma lb : LipschitzOnWith 1 H.B H.I := by
  apply lip zero_le_one
  intro s hs t ht hst
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (H.accumulates hs ht hst))]
  linarith only [H.pay hs,H.pay ht,H.increasing hs ht hst]
lemma lm (i : ι) : LipschitzOnWith 1 (H.β i) H.I := by
  apply lip zero_le_one
  intro s hs t ht hst
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (H.rises i hs ht hst))]
  have h : H.β i t-H.β i s ≤ H.B t-H.B s := (H.law _ hs _ ht hst).component i
  linarith only [h,H.pay hs,H.pay ht,H.increasing hs ht hst]
lemma ly : LipschitzOnWith 1 H.Y H.I := by
  apply lip zero_le_one
  intro s hs t ht hst
  linarith only [H.sec hs ht hst,H.pay hs,H.pay ht,H.accumulates hs ht hst]
lemma lu : LipschitzOnWith ⟨H.K,H.hn⟩ H.U H.I := by
  apply lip H.hn
  intro s hs t ht hst
  exact (H.law _ hs _ ht hst).cost.trans (mul_le_mul_of_nonneg_left
    (show H.B t-H.B s ≤ t-s by linarith only [H.pay hs,H.pay ht,H.increasing hs ht hst]) H.hn)
lemma lw : LipschitzOnWith ⟨H.K,H.hn⟩ H.W H.I := by
  apply lip H.hn
  intro s hs t ht hst
  rw [Real.norm_eq_abs]
  have he := lipschitzOnWith_iff_norm_sub_le.mp H.lu ht hs
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at he
  exact (profit_lip _ _).trans he

end Trace

end PL01.Family.Interp.Billiard
