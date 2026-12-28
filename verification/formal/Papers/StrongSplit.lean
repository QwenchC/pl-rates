import Family.SuperBand
/-! IV, Theorem 1(i). Direct proof by a two-site convex interpolation
inequality and a completed square. It does not rely on continuity at ℓ=p. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ}

namespace Sector
omit [CompleteSpace E]

lemma tiltScaled (B : Sector E) {k b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (x z : E) :
    0 ≤ 2*k^2*B.f z - 2*k*b*⟪B.g x,z-x⟫ - b*(2*k-b)*‖B.g x‖^2 := by
  have h := B.tilted x z (div_nonneg hb hk.le) ((div_le_one hk).mpr hb')
  field_simp at h
  linarith only [h]

set_option maxHeartbeats 1400000 in
lemma split_identity (B : Sector E) (x z : E) (p β : ℝ) :
    let b := β-p
    let k := 2*β-p
    let Δ := 1-p
    let P := B.g x
    2*k*(b^2*B.part p β x x + p*k*B.part p β x z) =
      ‖k • (p • z + b • x) - (Δ*β) • P‖^2 + Δ*β^2*(k-1)*‖P‖^2 +
      Δ*k*b^2*(2*B.f x - ‖P‖^2) +
      Δ*p*(2*k^2*B.f z - 2*k*b*⟪P,z-x⟫ - b*(2*k-b)*‖P‖^2) := by
  dsimp only [part,slope]
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,mul_pow,sq_abs,real_inner_comm x z,real_inner_comm (B.g x) x,
    real_inner_comm (B.g x) z]
  ring

theorem split_margin (B : Sector E) (x z : E) (hp : 0 < p) (hu : p ≤ 1) (ht : 1+p ≤ 2*β) :
    0 ≤ (β-p)^2*B.part p β x x + p*(2*β-p)*B.part p β x z := by
  have hk : 0 < 2*β-p := by linarith
  have hd := sub_nonneg.mpr hu
  have hx : 0 ≤ 2*B.f x - ‖B.g x‖^2 := by
    have h := B.interp x 0
    simp only [B.val,B.grad,sub_zero,inner_zero_left] at h
    linarith only [h]
  have hz := B.tiltScaled hk (show 0 ≤ β-p by linarith) (by linarith) x z
  have hj : 0 ≤ 2*β-p-1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(2*β-p) by positivity)
  rw [split_identity B x z p β]
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hd (sq_nonneg _)) hj) (sq_nonneg _)))
    (mul_nonneg (by positivity) hx)) (mul_nonneg (by positivity) hz)

end Sector

theorem Split.Update.strong_short {A : Split E} {x y : E}
    (h : A.Update β x y) (H : A.Data p p) (hu : p ≤ 1) (ht : 1+p ≤ 2*β) :
    A.F y ≤ ((β-p)/β)^2*A.F x := by
  have hp := H.hp
  have hb : 0 < β := by linarith
  obtain ⟨z,hz,he,_⟩ := H.growth h.1
  obtain ⟨B,_,hc⟩ := H.coordinates hu h
  have hz' : 0 ≤ p*(2*β-p) := mul_nonneg hp.le (by linarith)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hb)]
  have hx := mul_le_mul_of_nonneg_left
    (show A.F y+B.part p β (x-y) (x-y) ≤ A.F x by
      linarith only [hc x,h.reg_nonneg H h.1]) (sq_nonneg (β-p))
  have hw := mul_le_mul_of_nonneg_left
    (show A.F y+B.part p β (x-y) (z-y) ≤ 0 by
      linarith only [hc z,h.reg_nonneg H hz,he]) hz'
  linarith only [B.split_margin (x-y) (z-y) hp hu ht,hx,hw]

def strongAmp (p β : ℝ) := max |1-β| |β-p| / β

lemma strong_left (_hb : 0 < β) (ht : 2*β ≤ 1+p) (hp : p ≤ 1) :
    strongAmp p β = (1-β)/β := by
  have : |β-p| ≤ 1-β := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [strongAmp,abs_of_nonneg (show 0 ≤ 1-β by linarith),max_eq_left this]

lemma strong_right (ht : 1+p ≤ 2*β) (hp : p ≤ 1) :
    strongAmp p β = (β-p)/β := by
  have : |1-β| ≤ β-p := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [strongAmp,abs_of_nonneg (show 0 ≤ β-p by linarith),max_eq_right this]

theorem strong_exact (hp : 0 < p) (hu : p ≤ 1) (hb : 0 < β) :
    SharpBand (E:=E) p p {β} (fun t => (strongAmp p t)^2) := by
  rcases lt_or_ge (2*β) (1+p) with ht|ht
  · have hβ : β < 1 := by linarith
    have h : (2*β-1)*(β-p-p*(1-β)) ≤ 2*p*(1-β)^2 := by
      linarith only [mul_nonneg hb.le (sub_nonneg.mpr ht.le)]
    have H := last_sharp (E:=E) hp hu hu
    obtain ⟨A,ha,h0,h1,hs⟩ := H.2
    exact ⟨by
      rintro B hB t (rfl : t = β) x y hit
      dsimp only; rw [strong_left hb ht.le hu]
      exact H.1 B hB t ⟨hb,hβ,Or.inr h⟩ x y hit,
      A,ha,h0,h1,by
        rintro t (rfl : t = β) x
        dsimp only; rw [strong_left hb ht.le hu]
        exact hs t ⟨hb,hβ,Or.inr h⟩ x⟩
  obtain ⟨A,ha,h0,h1,hs⟩ := Scalar.model (s:=p) (t:=p)
    (abs_le.mpr ⟨by linarith,hu⟩) hp le_rfl le_rfl le_rfl
  refine ⟨?_,A,ha,h0,h1,?_⟩
  · rintro B hB t (rfl : t = β) x y hit
    dsimp only; rw [strong_right ht hu]
    exact hit.strong_short hB hu ht
  rintro t (rfl : t = β) x
  dsimp only; rw [strong_right ht hu]
  simpa only [add_sub_cancel_right] using hs _ hb x
end PL01.Family.PG
