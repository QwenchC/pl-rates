import Papers.FanPiece
/-! Paper IV. Local compactness and attainment of the global maximum in the penalty. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)


structure FanLaw (c : ℝ) : Prop where
  pos : 0<c
  zeroR : M.R 0=0
  zeroC : M.bias 0=0
  cont : Continuous M.bias
  growth : ∀ t,c*t^2 ≤ M.bias t
  active : ∀ P : R2,P≠0 → ∃ t,0 < M.pen P t
  db : ∀ t,t≠0 → HasDerivAt M.bias ((1-p)*(k*M.U t - M.angle t*M.X t)) t

def size (P : R2) := |P 0|+(1-p)*k*|P 1|
lemma size_nn (P : R2) (hp : p<1) (hk : 0<k) :
    0 ≤ size (p:=p) (k:=k) P := by unfold size;positivity

lemma size_cont : Continuous (size (p:=p) (k:=k)) := by unfold size;fun_prop

lemma limitR (hr : M.R 0=0) (t : ℝ) : |M.R t| ≤ |t| := by
  have hp := M.hp
  rcases lt_trichotomy t 0 with h|h|h
  · have he := M.bound_R h
    rw [hr,zero_sub,abs_neg] at he
    rw [abs_of_neg h]
    nlinarith
  · simp [h,hr]
  have he := M.bound_R h
  rw [hr,sub_zero,sub_zero] at he
  rw [abs_of_pos h]
  nlinarith

namespace FanLaw
variable {M : Motion ℓ p K k} {c : ℝ} (H : M.FanLaw c)
include H

lemma at0 (P : R2) : M.pen P 0=0 := by
  simp [pen,lift,H.zeroR,H.zeroC]

lemma restrict (ht : 0 ≤ M.pen P t) : c*|t| ≤ size (p:=p) (k:=k) P := by
  have hp := M.hi
  have hk := M.hk
  by_cases hz : t=0
  · simpa [hz] using size_nn P hp hk
  have h1 : M.R t * P 0 ≤ |t| * |P 0| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (M.limitR H.zeroR t) (abs_nonneg _)
  have h2 : t*P 1 ≤ |t| * |P 1| := by rw [← abs_mul];exact le_abs_self _
  have h3 : c*|t|^2 ≤ M.lift t P := by
    rw [sq_abs]
    exact (H.growth t).trans (sub_nonneg.mp ht)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  unfold lift at h3
  unfold size
  linear_combination h1+((1-p)*k)*h2+h3

lemma window {B : ℝ} (hB : size (p:=p) (k:=k) P ≤ B)
    (ht : 0 ≤ M.pen P t) : t ∈ Icc (-(B/c)) (B/c) :=
  abs_le.mp ((le_div_iff₀ H.pos).mpr (by rw [mul_comm];exact (H.restrict ht).trans hB))

lemma exists_arg (P : R2) : (M.arg P).Nonempty ∧ ∀ t, M.pen P t ≤ M.reg P := by
  let R := size (p:=p) (k:=k) P/c
  have h0 : (0:ℝ) ∈ Icc (-R) R := H.window le_rfl (H.at0 P).ge
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ (M.pen_cont H.cont P).continuousOn
  have hg (t : ℝ) : M.pen P t ≤ M.pen P x := by
    rcases le_total 0 (M.pen P t) with h|h
    · exact hm (H.window le_rfl h)
    exact h.trans ((H.at0 P).ge.trans (hm h0))
  have hb : IsGreatest (range (M.pen P)) (M.pen P x) :=
    ⟨mem_range_self x,by rintro _ ⟨t,rfl⟩;exact hg t⟩
  have he : M.pen P x=M.reg P := hb.csSup_eq.symm
  exact ⟨⟨x,he⟩,fun t => (hg t).trans he.le⟩

lemma nonneg (P : R2) : 0 ≤ M.reg P := (H.at0 P).ge.trans ((H.exists_arg P).2 _)

lemma compact_arg (P : R2) : IsCompact (M.arg P) := by
  apply isCompact_Icc.of_isClosed_subset
    (isClosed_eq (M.pen_cont H.cont P) (continuous_const (y:=M.reg P)))
  exact fun _ ht => H.window le_rfl ((H.nonneg P).trans ht.ge)

lemma bounded (P : R2) (t : ℝ) : M.line P t ≤ M.problem.F P := by
  rw [total,line,add_sub_assoc]; exact add_le_add le_rfl ((H.exists_arg P).2 _)

end FanLaw

end Motion

end PL01.Family.PG.Fan
