import Papers.Bridge
import Papers.FairCoin
/-! Paper III. Combine the planar path family and the dual calibration at any
positive initial objective value, by an exact Hilbert-space rescaling. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace TwoQuery
open Interp Oracle Module
variable {p H q R z w d β δ : ℝ}

theorem Covered.scale {k s : ℝ} (C : Covered p H k q)
    (hp : 0<p) (hp' : p<1) (hs : 0<s) :
    Covered p (s^2*H) (s*k) q := by
  intro t
  obtain ⟨F,x,y,F0,f0,g0,g1,hf⟩ := C (s⁻¹*t)
  refine ⟨Coin.zoom hs F0.1,s*x,s*y,Dual.Coin.zoom_valid hp hp' F0 hs,?_,?_,?_,?_⟩
  · change s^2*F.f (s⁻¹ • (0:Space))=_
    rw [smul_zero,f0]
  · change s • F.g (s⁻¹ • (0:Space))=_
    rw [smul_zero,g0,mul_smul]
  · change s • F.g (s⁻¹ • t • ax 0)=_
    rw [← mul_smul,g1,smul_add,mul_smul,mul_smul]
  intro u hu
  have h := hf (s⁻¹ • u) (by simp [hu])
  change _ ≤ s^2*F.f (s⁻¹ • u)
  linear_combination s^2*h

namespace Planar

variable {P T : Dual.Law (p/(1-p))}

lemma Bridge.arbitrary (B : Bridge (p/(1-p)) R z w)
    (hp : 0<p) (hp' : p<1) (hH : 0<H)
    (hq : q*initial (p/(1-p)) R ≤ terminal (p/(1-p)) w z) :
    ∃ k : ℝ, 0<k ∧ Covered p H k q := by
  let H₀ := initial (p/(1-p)) R
  have h0 : 0 < H₀ := add_pos_of_nonneg_of_pos
    (cost_nn (div_pos hp (sub_pos.mpr hp')) _) (by norm_num)
  let s := √(H/H₀)
  have hs : 0<s := by unfold s;positivity
  have he : s^2*H₀=H := by rw [show s^2=H/H₀ from sq_sqrt (by positivity),div_mul_cancel₀ _ h0.ne']
  have hh : Covered p (s^2*H₀) (s*1) q :=
    ((B.certificates hp hp' hq).cover hp hp').scale hp hp' hs
  rw [he,mul_one] at hh
  exact ⟨s,hs,hh⟩

theorem minimax [FiniteDimensional ℝ E] (C : Dual.Certificate P T q d β δ)
    (B : Bridge (p/(1-p)) R z w)
    (hp : 0<p) (hp' : p<1) (hH : 0<H)
    (hq : q*initial (p/(1-p)) R ≤ terminal (p/(1-p)) w z) :
    (6 ≤ finrank ℝ E → IsLeast (Dual.risks E p H (fun _ => True)) q) ∧
    (5 ≤ finrank ℝ E → IsLeast (Dual.risks E p H (fun M => M []=0)) q) ∧
    (3 ≤ finrank ℝ E → IsLeast (Dual.risks E p H SpanRule) q) := by
  obtain ⟨_,_,U⟩ := B.arbitrary hp hp' hH hq
  exact ⟨fun h => C.optimal hp hp' hH _ trivial (fun M _ => U.six M h),
    fun h => C.optimal hp hp' hH _ rfl (fun M hm => U.five M hm h),
    fun h => C.optimal hp hp' hH _ (Dual.span_policy _ _ _) (fun M hm => U.three M hm h)⟩

end Planar
end TwoQuery
end PL01.Family
