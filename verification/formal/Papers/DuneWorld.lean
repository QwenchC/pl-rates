import Papers.DuneScale
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
open Growth Fixed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : Smooth E}
variable {D : Ref E}

def ratio (η : ℝ) := (η*√η)^2/(1+(η*√η)^2)
def game (η ε : ℝ) := (1-V (ratio η) ε)/(η*√η)^2

structure Live (D : Ref E) (η ε : ℝ) : Prop extends Shared D where
  input : 0<η
  nn : 0≤ε
  step : D.δ=η*√η
  base : D.τ=√η
  mag : D.r=√(η^2+ε)
  price : D.F.f 0-D.h=game η ε
  init : ‖D.e‖≤ε*‖D.A‖
  next : ‖D.f‖≤ε*‖D.B‖
  every : ∀ t,∃ g,floors D.F D.h ε D.gen t g

structure World (η ε : ℝ) where
  V : Type
  [group : NormedAddCommGroup V]
  [space : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  ref : Ref V
  live : Live ref η ε

attribute [instance] World.group World.space World.complete

theorem represented (hp : 0<η) (he : 0≤ε) (hs : √(η^2+ε)≤1/1000000)
    (hb : 0<V (ratio η) ε) (hk : game η ε≤K) : Nonempty (World η ε) := by
  let δ := η*√η
  have hd : 0<δ := by unfold δ;positivity
  obtain ⟨A,hh⟩ := resistance (sq_pos_of_pos hd) he hb
  let G := scaled A.space.F hd
  let h := V (ratio η) ε/δ^2
  let X := δ⁻¹ • A.first
  let e := X-negGrad G 0
  have H : State G δ :=
    prepare hd rfl (A.admissible (by positivity)) A.space.start
  obtain ⟨h₁,h₂⟩ := scale_desk hd A hh
  have hr : negGrad G 0+e=X := add_sub_cancel _ _
  have hj : G.f 0-h=game η ε := by
    rw [show G.f 0=1/δ^2 by rw [show G=scaled A.space.F hd from rfl,scaled_f,smul_zero,A.space.start],
      show h=V (ratio η) ε/δ^2 from rfl,game,←sub_div]
  obtain ⟨g,hg,hy⟩ := h₂ W
  have H₀ : Scenario G η ε h e g := by
    refine ⟨hp,he,hs,H.law,H.norm,hj.trans_le hk,h₁,?_,?_,?_⟩
    · rw [hr];exact hg
    · rw [hr];exact hy
    · intro t _
      rw [hr]
      exact h₂ t
  obtain ⟨C,hC⟩ := H₀.shared
  refine ⟨⟨A.space.V,reference G η ε h e g C,hC,hp,he,rfl,rfl,rfl,hj,H₀.readA,H₀.readB,?_⟩⟩
  change ∀ t,∃ g,floors G h ε (negGrad G 0+e) t g
  rw [hr]
  exact h₂

end PL01.Family.Coin.Noise.OracleGame
