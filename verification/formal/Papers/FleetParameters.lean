import Papers.FleetLaws
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

def acceptable (K : Couple N (N/2)) (η ε δ : ℝ) (Z : Mat N) :=
  triangular Z → 0<δ →
  Legal (K.block δ) δ η Z ∧
  Usable K.test δ (spec K η δ Z).2 ∧ cap K.test (spec K η δ Z)<cutoff N ∧
  ‖Z‖^2*ε≤earn (K.block δ)*(height K.test (spec K η δ Z)-(K.row δ).t^2/2)

lemma accepts (h : Follows K (mid N) η b ε) (hr : Rate K η) (hb : 0≤b) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0), acceptable K η ε x.1 x.2 := by
  filter_upwards [price_event K hr,dominant_near K η,
    cap_event K η,separation_event h hb] with x hp hd hc hv hz hs
  exact ⟨⟨hz,hd.1,hd.2,hp hz hs⟩,(hc hz hs).1,(hc hz hs).2,hv hz hs⟩

theorem parameters (K : Couple N (N/2)) :
    ∃ η r : ℝ, 0<η ∧ 0<r ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),Laws (K.block δ) δ η r := by
  obtain ⟨η,hη,hr⟩ := all_rows K
  have hh := hr
  obtain ⟨b,ε,hb,he,hf,_⟩ := hh
  obtain ⟨r,hp,hu⟩ := local_radius (P:=acceptable K η ε) (accepts hf hr hb)
  refine ⟨η,r,hη,hp,?_⟩
  have h₀ := hu.and ((strict_bound K hp he).and ((rates_positive K).and
    ((positive_heights K).and ((clip_event K hη hp).and ((silent_event K η hp).and K.tight_event)))))
  filter_upwards [h₀.filter_mono nhdsWithin_le_nhds,K.points] with δ h hD
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have hd := hD.price.pos
  refine ⟨K.hn,hd,hη,hp,h₃,h₄,fun Z hz hr => (h₁ Z hr hz hd).1,
    ?_,h₅,h₆,fun q hq => hD.later h₇ K.hk hq,hD.score K.hk.le⟩
  intro Z hz hZ
  obtain ⟨_,ha,hb,hc⟩ := h₁ Z hZ.le hz hd
  exact small_mass hD hZ ha hb hc h₂

end PL01.Family.Coin.Fixed.Core.Star
