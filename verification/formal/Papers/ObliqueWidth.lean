import Papers.ChordCoords
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

lemma eq_a : k κ' d*(e+O.σ*O.C.z)=r-κ'.m*r := by
  rw [← O.cos_id,← mul_assoc,k,O.C.coord₁,O.proj,O.last]
lemma eq_b : k κ' d*(O.σ-e*O.C.z)=r*O.C.v+κ'.m*(O.C.z*r) := by
  rw [← O.sin_id,← mul_assoc,k,O.C.coord₂,O.last,mul_comm O.C.v]
lemma jump_eq : k κ' d*O.σ*(M O.C.z)^2=r*(O.C.v+O.C.z) := by
  rw [Msq]
  linarith only [O.eq_b,congrArg (fun t => t*O.C.z) O.eq_a]
lemma B_alt (hw : 0<w) :
    k κ' d*O.σ*(M O.C.z*w)*O.curv w=O.B := by
  have hv := O.hz.trans O.C.later
  have hr := O.C.rpos
  rw [curv,O.C.B_end hw,O.last,B,← Msq]
  have he := Mpos O.C.z
  field_simp
  first | exact O.jump_eq | linarith only [O.jump_eq,congrArg (fun t => κ'.A*t) O.jump_eq]

lemma slope_lower (hm : 0<κ.m) :
    O.σ/(r+e*d)<O.C.v := by
  have hm' := O.L.m.symm ▸ mul_pos O.L.pos hm
  have h1 := O.chord
  rw [chordRatio,lt_div_iff₀ O.β_pos] at h1
  have hc : 0<k κ' d*e+κ'.m*r :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by unfold k; exact
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm'.le O.hd.le)).le)
      O.he) (mul_pos hm' O.C.rpos)
  rw [div_lt_iff₀ O.β_pos]
  apply lt_of_mul_lt_mul_left _ O.C.rpos.le
  have hh := congrArg (fun t => t*(r+e*d)) O.eq_b
  have hu := mul_lt_mul_of_pos_left h1 hc
  unfold k at hh hu
  linarith only [hu,hh]

lemma B_lt (hm : 0<κ.m) :
    O.B<κ'.A*(1+O.C.z^2)*(1+d) := by
  have hv := O.hz.trans O.C.later
  have ht : O.C.z<d*O.C.v := by
    have hh := mul_lt_mul_of_pos_left (O.slope_lower hm) O.hd
    rw [← mul_div_assoc] at hh
    exact O.chord.trans hh
  exact mul_lt_mul_of_pos_left (add_lt_add_right ((div_lt_iff₀ hv).mpr ht) _)
    (mul_pos κ'.Apos (by positivity))

lemma widthPos : 0<O.c-O.C.z := sub_pos.mpr (O.chord.trans O.wide)
lemma front_pos : 0<O.front := by
  have hh : O.c= r*O.σ/(d+e*r) := rfl
  have hs : O.C.z*(r+e*d)<d*O.σ := (lt_div_iff₀ O.β_pos).mp O.chord
  rw [front,hh,div_mul_eq_mul_div,sub_pos,div_lt_iff₀ O.α_pos]
  linarith only [hs,congrArg (fun t => t*(r*O.C.z)) O.sumsq]

end Orbit

end Relative.ScalePath
end PL01.Family
