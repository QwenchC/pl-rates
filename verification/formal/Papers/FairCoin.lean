import Papers.FairBound
import Family.RZoom
/-! Paper III. A dimension-independent lottery of two fixed triples. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {p θ t : ℝ} {F : Smooth E}

lemma zoom_valid (hp : 0<p) (hp' : p<1) (hF : Lift.convexPL p F) (ht : 0<t) :
    Lift.convexPL p (PL01.Family.Coin.zoom ht hF.1) := by
  have hl := sub_pos.mpr hp'
  have he : p/(1-p)/(1+p/(1-p))=p := by field_simp;ring
  have hm : PL01.Family.Coin.Model (p/(1-p)) F := by
    rw [PL01.Family.Coin.Model,he];exact hF
  have h : PL01.Family.Coin.Model (p/(1-p)) (PL01.Family.Coin.zoom ht hF.1) := hm.zoom ht
  rw [PL01.Family.Coin.Model,he] at h
  exact h

lemma zoom_out (hF : Lift.convexPL p F) (ht : 0<t) (d β δ θ Δ : ℝ) :
    let G := PL01.Family.Coin.zoom ht hF.1
    G.f (out G d β δ θ Δ) = t^2*F.f (out F d β δ θ Δ) := by
  intro G
  have hg : G.g 0=t • F.g 0 := by
    change t • F.g (t⁻¹ • (0:E))=_
    rw [smul_zero]
  have he : first G d Δ=t • first F d Δ := by rw [first,first,hg];module
  have hb : G.g (first G d Δ) = t • F.g (first F d Δ) := by
    change t • F.g (t⁻¹ • first G d Δ) = _
    rw [he,inv_smul_smul₀ ht.ne']
  have ho : out G d β δ θ Δ=t • out F d β δ θ Δ := by
    rw [out,out,hg,hb,he]
    module
  change t^2*F.f (t⁻¹ • out G d β δ θ Δ) = _
  rw [ho,inv_smul_smul₀ ht.ne']

variable {P T : Law (p/(1-p))}

theorem ratio (C : Certificate P T Q d β δ) (R : Profile P T d)
    (hp : 0<p) (hp' : p<1) (hd : 0<d) (ht : R.permitted p β t)
    (hF : Lift.convexPL p F) (h₀ : 0<F.f 0) :
    (F.f (out F d β δ (R.shift t) (-(t^2)))+F.f (out F d β δ (R.shift t) (t^2)))/2 ≤
      (Q - R.pressure p/4*t^5)*F.f 0 := by
  let s := √(1/F.f 0)
  have hs : 0<s := by unfold s;positivity
  have he : s^2*F.f 0=1 := by rw [show s^2=1/F.f 0 from sq_sqrt (by positivity)];field_simp
  have hG : (PL01.Family.Coin.zoom hs hF.1).f 0=1 := by
    change s^2*F.f (s⁻¹ • (0:E))=1
    rw [smul_zero,he]
  have hu := normalized C R hp hp' hd ht (zoom_valid hp hp' hF hs) hG
  rw [zoom_out hF hs,zoom_out hF hs] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linear_combination hu/2 + (R.pressure p/4*t^5-Q)*he

/-- Expected performance for a fair bit and an objective chosen before the bit is drawn. -/
theorem improvement (C : Certificate P T Q d β δ) (R : Profile P T d)
    (hp : 0<p) (hp' : p<1) (hd : 0<d) :
    ∃ (d₁ δ₁ d₂ δ₂ ε : ℝ), 0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V, Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ β δ₁) 2)+F.f (Oracle.query F (policy d₂ β δ₂) 2))/2 ≤
        (Q-ε)*F.f 0 := by
  have hk := R.pressure_pos hp
  obtain ⟨t,ht⟩ := choose (R.growth (R.budget β)) (R.coeff (2*(3+d))) (P.U 1) hk
  have ht' := ht.1
  refine ⟨d+(-(t^2)),δ-(-(t^2))*R.shift t,d+t^2,δ-t^2*R.shift t,
    R.pressure p/4*t^5,by positivity,?_⟩
  intro V _ _ _ F hF h0
  rw [← implements,← implements]
  exact ratio C R hp hp' hd ht hF h0

end Coin
end TwoQuery.Dual
end PL01.Family
