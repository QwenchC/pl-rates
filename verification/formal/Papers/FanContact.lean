import Papers.FanCompact
/-! Paper IV. The envelope, its active parameters, and the true PL inequality for pairs. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

lemma at_arg (h : t ∈ M.arg P) : M.line P t=M.problem.F P := by
  rw [total,line,add_sub_assoc]
  exact congrArg (quad (ℓ:=ℓ) P+·) h

namespace FanLaw
variable {M : Motion ℓ p K k} {c : ℝ} (H : M.FanLaw c)
include H


lemma zero : M.problem.F 0=0 := by
  obtain ⟨t,ht⟩ := (H.exists_arg 0).1
  have h0 : 0 ≤ M.bias t := le_trans (mul_nonneg H.pos.le (sq_nonneg _)) (H.growth t)
  have h : M.pen 0 t=M.reg 0 := ht
  simp [pen,lift] at h
  rw [total]
  simp only [quad,PiLp.zero_apply]
  linarith [H.nonneg 0]

lemma convex : ConvexOn ℝ univ M.reg := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  obtain ⟨t,ht⟩ := (H.exists_arg (a • x + b • y)).1
  have hh : M.pen (a • x + b • y) t=a*M.pen x t+b*M.pen y t := by
    simp [pen,lift]
    linear_combination (M.bias t)*he
  rw [← show M.pen (a • x + b • y) t=_ from ht,hh]
  exact add_le_add (mul_le_mul_of_nonneg_left ((H.exists_arg x).2 _) ha)
    (mul_le_mul_of_nonneg_left ((H.exists_arg y).2 _) hb)

lemma continuous : Continuous M.problem.F := by
  have hc : Continuous M.reg := continuousOn_univ.mp (H.convex.continuousOn isOpen_univ)
  exact (show Continuous (quad (ℓ:=ℓ)) by unfold quad;fun_prop).add hc

lemma station (hP : P≠0) (ht : t ∈ M.arg P) : M.stationary P t := by
  obtain ⟨v,hv⟩ := H.active P hP
  have hn : t≠0 := by
    intro he
    have h : M.pen P t=M.reg P := ht
    rw [he,H.at0] at h
    exact (not_lt.mpr h.ge) (hv.trans_le ((H.exists_arg P).2 v))
  have hm : IsLocalMax (M.line P) t :=
    Eventually.of_forall (fun u => (H.bounded P u).trans (M.at_arg ht).ge)
  have hd := hm.hasDerivAt_eq_zero
    ((((M.dr t hn).mul_const (P 0)).fun_add
      (((hasDerivAt_id' t).const_mul ((1-p)*k)).mul_const (P 1))).const_add
        (quad (ℓ:=ℓ) P) |>.fun_sub (H.db t hn))
  apply mul_left_cancel₀ (sub_pos.mpr M.hi).ne'
  unfold disp
  linear_combination hd

lemma pair (hP : P≠0) : PairBound (M.slopes P) (2*p*M.problem.F P) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ s hs
  exact M.mixtures (H.station hP hu) (H.station hP hv) (M.at_arg hu) (M.at_arg hv) hs

lemma active_PL (ht : t ∈ M.arg P) : 0 ≤ M.problem.F P := by
  by_cases hp : P=0
  · rw [hp,H.zero]
  rw [← M.at_arg ht]
  exact M.nonnegative (H.station hp ht)

end FanLaw

end Motion

end PL01.Family.PG.Fan
