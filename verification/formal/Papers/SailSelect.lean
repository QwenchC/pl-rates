import Papers.SailOrderGerm
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {F : Finset ι} {U V : Vec ι}
  {P : E × Vec ι → E × Vec ι} {B : Word F → E × Vec ι → E × Vec ι}
  {D D₁ : E × Vec ι →L[ℝ] E × Vec ι} {w₀ : Word F}

variable {G : E × Vec ι → E × Vec ι} {R : Word F → E × Vec ι → E × Vec ι}

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma frequency (g : ℝ → E × Vec ι) (F : Finset ι) :
    ∃ j : Word F, ∃ᶠ t in 𝓝[>] (0:ℝ), sector j (g t) := by
  exact frequently_exists.mp (Eventually.frequently (Eventually.of_forall fun _ =>
    ⟨_,sorted_order F _⟩))

lemma Solved.select (S : Solved sector P B (x₀,U) G R) (H : Selection sector P B (x₀,U))
    {Y : ℝ → E × Vec ι} (hY : ContDiffAt ℝ ω Y 0) (he : Y 0=P (x₀,U)) :
    ∃ j : Word F,Decr U j.val ∧
      R j (Y 0)=(x₀,U) ∧ ContDiffAt ℝ ω (fun t => R j (Y t)) 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ),G (Y t)=R j (Y t) ∧ sector j (R j (Y t)) ∧ P (R j (Y t))=Y t := by
  obtain ⟨j,hj⟩ := frequency (fun t => G (Y t)) F
  have ht : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (P (x₀,U))) := by
    rw [←he]
    exact hY.continuousAt.continuousWithinAt.tendsto
  have hh := ht.eventually S.agree
  obtain ⟨t,h₁,h₂⟩ := (hj.and_eventually hh).exists
  have hd := (h₂ j h₁).1
  obtain ⟨hv,hc,hx⟩ := S.extension j hd
  have hr : ContDiffAt ℝ ω (fun t => R j (Y t)) 0 := by
    rw [←he] at hc
    exact hc.comp 0 hY
  have hu : ∃ᶠ t in 𝓝[>] (0:ℝ), sector j (R j (Y t)) := by
    apply (hj.and_eventually hh).mono
    rintro t ⟨h₁,h₂⟩
    rw [←(h₂ j h₁).2]
    exact h₁
  have hz := analytic_order (Y:=fun t => (R j (Y t)).2) (contDiffAt_snd.comp 0 hr) hu
  have hlim : Tendsto (fun t => R j (Y t)) (𝓝[>] (0:ℝ)) (𝓝 (x₀,U)) := by
    have h := hr.continuousAt.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
    simpa only [he,hv] using h
  have lem : ∀ᶠ t in 𝓝[>] (0:ℝ), P (R j (Y t))=Y t := by
    filter_upwards [hz,ht.eventually hx,hlim.eventually H.coincides] with t hd ht hC
    exact (hC _ hd).trans ht
  refine ⟨j,hd,by rw [he,hv],hr,?_⟩
  filter_upwards [hz,lem,hlim.eventually S.left] with t hd he hh
  rw [he] at hh
  exact ⟨hh,hd,he⟩

end PL01.Family.Coin.Fixed.Core.Saddle
