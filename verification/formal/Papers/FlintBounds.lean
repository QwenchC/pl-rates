import Papers.FlintLeg
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

def regime := (atTop : Filter ℝ).curry (𝓝[>] (0:ℝ))

lemma rise {P : ℝ → Prop} (h : ∀ᶠ t in atTop,P t) : ∀ᶠ x in regime,P x.1 := by
  rw [regime,eventually_curry_iff]
  exact h.mono fun _ he => Eventually.of_forall fun _ => he

lemma fall {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ),P t) : ∀ᶠ x in regime,P x.2 := by
  rw [regime,eventually_curry_iff]
  exact Eventually.of_forall fun _ => h

lemma base_bound {f : ℝ → ℝ} (h : ContinuousAt f 0) :
    ∀ᶠ x in regime,|f x.2|≤x.1 := by
  rw [regime,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop |f 0|] with y hy
  exact ((h.abs.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds).mono fun _ hx => hx.le

lemma base_pos {f : ℝ → ℝ} (h : ContinuousAt f 0) (hp : 0<f 0) :
    ∀ᶠ x in regime,1≤x.1*f x.2 := by
  have he := base_bound (f:=fun x => (f x)⁻¹) (h.inv₀ hp.ne')
  filter_upwards [he,fall ((h.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds)] with x hx hy
  exact (div_le_iff₀ hy).mp (by rw [one_div];exact (le_abs_self _).trans hx)

variable {E : Type*} [TopologicalSpace E] {J : Set E} {F : ℝ → E → ℝ}
lemma compact_bound (hJ : IsCompact J)
    (h : ∀ x∈J,ContinuousAt (fun p : ℝ × E => F p.1 p.2) (0,x)) :
    ∀ᶠ x in regime,∀ y∈J, |F x.2 y|≤x.1 := by
  have hv : ContinuousOn (fun y => |F 0 y|) J := fun y hy =>
    ((h y hy).abs.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨b,hb⟩ := (hJ.image_of_continuousOn hv).bddAbove
  rw [regime,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop b] with c hc
  apply Eventually.filter_mono nhdsWithin_le_nhds
  refine Star.uniform hJ ?_
  intro y hy
  exact ((h y hy).abs.eventually
    (gt_mem_nhds (lt_of_le_of_lt (hb ⟨y,hy,rfl⟩) hc))).mono fun _ ht => ht.le

lemma compact_pos (hJ : IsCompact J)
    (h : ∀ x∈J,ContinuousAt (fun p : ℝ × E => F p.1 p.2) (0,x))
    (hp : ∀ x∈J,0<F 0 x) :
    ∀ᶠ x in regime,∀ y∈J, 1≤x.1*F x.2 y := by
  have he := compact_bound (F:=fun t x => (F t x)⁻¹) hJ
    (fun x hx => (h x hx).inv₀ (hp x hx).ne')
  have hu : ∀ᶠ t in 𝓝 (0:ℝ),∀ y∈J,0<F t y :=
    Star.uniform hJ (fun y hy => (h y hy).eventually (lt_mem_nhds (hp y hy)))
  filter_upwards [he,fall (hu.filter_mono nhdsWithin_le_nhds)] with x hx hh y hy
  exact (div_le_iff₀ (hh _ hy)).mp (by rw [one_div];exact (le_abs_self _).trans (hx y hy))

end PL01.Family.Coin.Fixed.Core.Star.Fair
