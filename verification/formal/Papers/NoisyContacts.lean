import Papers.NoisyOrbit
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def full := (O.stream D).trace.objective
def finite (i : ℕ) := (O.tail D i).trace.objective

lemma ad : Admissible (O.full D) κ.p κ.lower := by
  let S := O.stream D
  obtain ⟨k,hk,he⟩ := S.endpoint
  exact ⟨S.trace.objective_pl,S.trace.objective_lower,S.trace.objective_nn,
    k.1,S.trace.zero_at_end hk he⟩

lemma cut_ad (i : ℕ) : Admissible (O.finite D i) κ.p κ.lower := by
  let S := O.tail D i
  exact ⟨S.trace.objective_pl,S.trace.objective_lower,S.trace.objective_nn,
    S.endPt,S.trace.zero_at_end (k:=(S.endPt,0)) S.end_mem rfl⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma plane (i : ℕ) :
    O.grad D i+κ.m • O.joint D i=(O.stream D).q i :=
  O.L.slope (O.C.basePt D i) (O.C.gradAt D i)

lemma hit (i : ℕ) :
    (O.full D).g (O.point D i)=O.grad D i ∧ (O.full D).f (O.point D i)=O.val i := by
  have hm := (O.stream D).contact i
  rw [← O.plane D] at hm
  have H := (O.stream D).trace.at_score_min (g:=O.grad D i) ((O.stream D).vertex i) hm
  exact ⟨H.1,H.2.trans (O.price D i)⟩

lemma finite_hit {i j : ℕ} (hi : i≤j) :
    (O.finite D j).g (O.point D i)=O.grad D i ∧
    (O.finite D j).f (O.point D i)=O.val i := by
  have hm : IsMinOn (score κ ((O.stream D).q i)) (O.tail D j).K ((O.stream D).data i) :=
    (O.tail D j).contact hi
  rw [← O.plane D] at hm
  have H := (O.tail D j).trace.at_score_min (g:=O.grad D i) ((O.tail D j).vertex hi) hm
  exact ⟨H.1,H.2.trans (O.price D i)⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma unscale (i : ℕ) {v : E × ℝ}
    (hh : (r^i)^2/(2*κ'.a)+⟪O.grad D i,v.1-O.C.basePt D i⟫+
      κ'.a/2*‖v.1-O.C.basePt D i‖^2 ≤ v.2^2/(2*κ'.a)) :
    (r^i)^2/(2*κ.a)+⟪O.grad D i,(pack b v).1-O.joint D i⟫+
      κ.a/2*‖(pack b v).1-O.joint D i‖^2 ≤ (pack b v).2^2/(2*κ.a) := by
  have hb := O.L.pos
  have ha := κ.ha
  rw [O.L.a] at hh
  simp only [pack,joint,← smul_sub,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  field_simp at hh ⊢
  linarith only [hh]

lemma cut_support (i : ℕ) (y : E) :
    O.val i+⟪O.grad D i,y-O.point D i⟫+κ.p/2*‖y-O.point D i‖^2 ≤ (O.finite D i).f y := by
  rw [← O.price D]
  apply (O.tail D i).trace.strong_at (o:=O.joint D i)
  intro u hu
  obtain ⟨v,hv,rfl⟩ := O.L.cut_subset (O.C.cutTail D i) hu
  exact O.unscale D i (O.C.cut_strong D i v hv)

end Orbit

end Relative.ScalePath
end PL01.Family
