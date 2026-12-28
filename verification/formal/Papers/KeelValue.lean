import Papers.KeelHard
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

theorem exact_prices (R : Schedule N) (B : ℝ)
    (h : detValue (R.δ^2/(1+R.δ^2)) N≤B ∧ Wm (R.δ^2/(1+R.δ^2)) N 1≤B)
    (he : R.prize=B) : detValue (R.δ^2/(1+R.δ^2)) N=B ∧ Wm (R.δ^2/(1+R.δ^2)) N 1=B := by
  have hd : B≤detValue (R.δ^2/(1+R.δ^2)) N := he ▸ lower R
  have ht : detValue (R.δ^2/(1+R.δ^2)) N≤Wm (R.δ^2/(1+R.δ^2)) N 1 := by
    apply le_csInf
    · refine ⟨1,fun _ => 0,fun _ => 1,fun _ => zero_le_one,by simp,?_⟩
      intro E _ _ _ F hF h₀
      simp [output,played,place,h₀]
    exact fun _ hx => Steps.dominates (by have := R.hn;omega) R.hd rfl hx
  exact ⟨h.1.antisymm hd,h.2.antisymm (hd.trans ht)⟩

variable (K : Couple N (N/2))

theorem fixed_budget :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      detValue (δ^2/(1+δ^2)) N=K.value δ ∧ Wm (δ^2/(1+δ^2)) N 1=K.value δ ∧
      ∃ R : Schedule N,R.δ=δ ∧ R.B=K.block δ := by
  obtain ⟨η,r,_,_,h⟩ := parameters K
  filter_upwards [h,K.bound] with δ hv he
  let R : Schedule N := ⟨K.block δ,δ,η,r,hv⟩
  have H := exact_prices R _ he rfl
  exact ⟨H.1,H.2,R,rfl,rfl⟩

theorem value_at :
    ∀ᶠ p in 𝓝[>] (0:ℝ), ∃ δ : ℝ,0<δ ∧ p=δ^2/(1+δ^2) ∧
      detValue p N=1-δ^2*meanLoss (K.scheme δ) (K.mat δ) ∧ Wm p N 1=detValue p N := by
  filter_upwards [Steps.scale_event ((fixed_budget K).and K.points)] with p hp
  obtain ⟨δ,⟨⟨he,hw,_⟩,h⟩,hd,_,ep,_⟩ := hp
  refine ⟨δ,hd,ep,?_⟩
  rw [ep,hw,he,Couple.mat,Couple.scheme,h.score K.hk.le]
  exact ⟨rfl,rfl⟩

end PL01.Family.Coin.Fixed.Core.Star.Play
