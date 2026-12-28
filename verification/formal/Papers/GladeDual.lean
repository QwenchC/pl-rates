import Papers.GladeVariations
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

structure Dual (w g : ι → ℝ) (x : ℝ) (ρ : ι → ℝ) (b : ℝ) : Prop where
  nonneg : 0≤b
  free : b*(OracleGame.Ladder.avg ρ w-x)=0
  line : ∀ i,OracleGame.Ladder.avg ρ g+b*x≤g i+b*w i

theorem Stationary.exists_dual (A : Stationary w g x ρ) {i₀ : ι} (h₀ : w i₀<x) :
    ∃ b,Dual w g x ρ b := by
  classical
  rcases A.bound.eq_or_lt with h|h
  case inr =>
    exact ⟨0,le_rfl,by ring,fun i => by simpa only [zero_mul,add_zero] using A.inactive h i⟩
  let S := univ.filter fun i => w i<x
  have hs : S.Nonempty := ⟨i₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun i => (g i-OracleGame.Ladder.avg ρ g)/(x-w i)) hs
  have hu := (mem_filter.mp hi).2
  let b := (g i-OracleGame.Ladder.avg ρ g)/(x-w i)
  have hp := sub_pos.mpr hu
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr (A.single hu.le)) hp.le
  have he : b*(x-w i)=g i-OracleGame.Ladder.avg ρ g := div_mul_cancel₀ _ hp.ne'
  refine ⟨b,hb,by rw [h,sub_self,mul_zero],fun j => ?_⟩
  rcases lt_trichotomy (w j) x with hj|hj|hj
  · have hf : b≤(g j-OracleGame.Ladder.avg ρ g)/(x-w j) := hm _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
    linarith only [(le_div_iff₀ (sub_pos.mpr hj)).mp hf]
  · rw [hj]
    exact add_le_add (A.single hj.le) le_rfl
  apply le_of_mul_le_mul_left _ hp
  linarith only [A.combine hu hj,congrArg ((w j-x)*·) he]

lemma Dual.compare (h : Dual w g x ρ b) (hq : Prob q) :
    OracleGame.Ladder.avg ρ g+b*x≤OracleGame.Ladder.avg q g+b*OracleGame.Ladder.avg q w := by
  have he := hq.ge (f:=fun i => g i+b*w i) (fun i _ => h.line i)
  rwa [avg_add,avg_scale] at he

lemma Solves.dual (A : Solves f v w t x ρ) {i₀ : ι} (h₀ : w i₀<x) :
    ∃ b,Dual w (linear f v t ρ) x ρ b :=
  (show Stationary w (linear f v t ρ) x ρ from ⟨A.prob,A.bound,fun _ => A.first⟩).exists_dual h₀

end PL01.Family.Coin.Noise.Compute
