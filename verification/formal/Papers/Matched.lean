import Papers.CompanionBound
import Papers.StationaryData
/-! Two actual objectives with the same quadratic tail. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}

variable {σ : ℝ}

structure Matched (F J : Smooth E) (o x : E) (p ℓ H Q c σ R : ℝ) (Y : E) (θ : ℝ) : Prop where
  pad : Pad F o x p ℓ H Q c Y θ
  other : Companion J o c σ
  cpos : c ∈ Ioo (0:ℝ) 1
  spos : σ ∈ Ioo (0:ℝ) 1
  rpos : 0 < R
  same : ∀ y, R ≤ ‖y-o‖ → F.f y=J.f y ∧ F.g y=J.g y

theorem match_models [FiniteDimensional ℝ E] (D : Template M o x B p H Q Y θ) :
    ∃ F J : Smooth E, ∃ c σ R, Matched F J o x p (-M.m/(1-M.m)) H Q c σ R Y θ := by
  obtain ⟨c,hc,U,C,hC,hD⟩ := truncate D
  let b := max U (16/c)
  have hb : 16/c ≤ b := le_max_right ..
  have hc' := hc.1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨F,hF,L,hL⟩ := hD b (le_max_left ..)
  let t := Cloud.rate b
  have ht : 0 < t := Cloud.rate_pos hb0
  have ht' : t < 1 := Cloud.rate_lt hb0.le
  have hδ : 1-t ≤ c/16 := by
    have h1 : 16 ≤ b*c := (div_le_iff₀ hc').mp hb
    unfold t Cloud.rate
    field_simp
    linarith
  let K := (1-t)/(2*C)
  have hK : 0 < K := div_pos (sub_pos.mpr ht') (by positivity)
  have he : C*K = (1-t)/2 := by unfold K;field_simp
  have hu : t+C*K ≤ 1 := by linarith
  obtain ⟨G⟩ := Gate.small E hK
  let J := G.shifted o ht hC hu
  let R := max (max L G.radius) 0+1
  refine ⟨F,J,c,(1-t)/2,R,hF,G.bound o hC hK ht hu he ht' hc hδ,hc,
    ⟨half_pos (sub_pos.mpr ht'),by linarith⟩,by unfold R;positivity,fun y hy => ?_⟩
  have h₁ : max L G.radius < ‖y-o‖ := lt_of_lt_of_le
    (lt_add_of_le_of_pos (le_max_left ..) one_pos) hy
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₁
  obtain ⟨hf,hg⟩ := hL y h₂.le
  simp only [hf,hg,J,Gate.shifted,t,G.tail _ h₃.le,G.tail_zero h₃,mul_one,smul_zero,add_zero,
    and_self]

theorem planar (k : Param) (hm : 0 < k.m) :
    ∃ F J : Smooth Plane, ∃ o x c σ R Y, Matched F J o x k.p k.lower
      (starStep k) (Remote.optimumAt k) c σ R Y 0 := by
  obtain ⟨M,o,x,B,Y,he,D⟩ := stationary k hm
  obtain ⟨F,J,c,σ,R,h⟩ := match_models D
  rw [he] at h
  exact ⟨F,J,o,x,c,σ,R,Y,h⟩

end PL01.Family.Ties
