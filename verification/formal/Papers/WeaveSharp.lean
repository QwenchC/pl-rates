import Papers.ReturnSharp
import Papers.WeaveUpper
/-! Paper IV. A direct proof using a smooth splice of two multiplier laws.
The original Riccati certificate on the entire arc and the numerical oracle
for the low range are not used by sharp_low. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Frame
variable {L : Frame p ℓ}
namespace Join
variable (j : L.Join t)
include j

lemma radial_low (h : x∈Ioo (L.rβ 0) (L.rβ t)) (H : ℓ≤3/4) :
    Upper p ℓ x (1/L.L0 t x) := by
  obtain ⟨z,hz,rfl⟩ := j.rr.onto _ (Ioo_subset_Icc_self h)
  have hs : z∈Ioo (0:ℝ) t :=
    ⟨hz.1.lt_of_ne (fun e => h.1.ne (congrArg L.rβ e)),
     hz.2.lt_of_ne (fun e => h.2.ne (congrArg L.rβ e))⟩
  obtain ⟨B,D,h1,_,_⟩ :=
    (j.spot hz).round_witness hs.1 (j.open_pos (Ioo_subset_Ico_self hs))
  have he : L.Spot B.z := by rw [h1];exact j.spot hz
  obtain ⟨T,hT,hA⟩ := Seed.Mirror.Weave.radial_weight he H D
  rw [L0,j.l_eval hz]
  exact D.back_upper hT hA

lemma line_low (h : x∈Ioo (L.rβ t) (cut ℓ)) (H : ℓ≤3/4) :
    Upper p ℓ x (1/L.L0 t x) := by
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ (Ioo_subset_Icc_self h)
  have hs : z∈Ioo (0:ℝ) t := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · intro e;rw [← e,line_zero] at h;exact lt_irrefl _ h.2
    intro e;rw [e,← j.β_eq] at h;exact lt_irrefl _ h.1
  obtain ⟨B,D,h1,_⟩ :=
    (j.spot hz).straight_witness hs.1 (j.open_pos (Ioo_subset_Ico_self hs))
  have he : L.Spot B.z := by rw [h1];exact j.spot hz
  obtain ⟨T,hT,hA⟩ := Seed.Mirror.Weave.straight_weight he H D
  rw [L0,j.r_eval j.L_eq hz]
  exact D.back_upper hT hA

theorem upper_low (h : x∈Ioo (L.rβ 0) (cut ℓ)) (H : ℓ≤3/4) :
    Upper p ℓ x (L.amp t x) := by
  rw [amp,j.center (Ioo_subset_Icc_self h)]
  rcases lt_trichotomy x (L.rβ t) with hx|rfl|hx
  · exact j.radial_low ⟨h.1,hx⟩ H
  · have he : 0<L.rβ t := by linarith [h.1,L.radial_zero.1]
    have hp := j.inv_pos he
    rw [j.center (Ioo_subset_Icc_self h)] at hp
    have hc := j.cL.continuousAt (Icc_mem_nhds h.1 h.2)
    apply upper_closed (d:=fun r => 1/L.L0 t r) he
      (continuousAt_const.div hc hp.ne').continuousWithinAt
    filter_upwards [Ioo_mem_nhdsGT h.2] with y hy
    exact j.line_low hy H
  exact j.line_low ⟨hx,h.2⟩ H

theorem sharp_low (H : ℓ≤3/4) (hb : 0<β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (L.amp t β^(2*N)) :=
  j.all_sharp hb (fun h => j.upper_low h H) N

/-- Only the high-curvature budget is needed by this reduction. -/
theorem sharp_except_high
    (h : 3/4<ℓ → ∀ z∈Ioo (0:ℝ) t,L.HighSigns z)
    (hb : 0<β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (L.amp t β^(2*N)) := by
  rcases le_or_gt ℓ (3/4) with hl|hl
  · exact j.sharp_low hl hb N
  exact j.full (fun z hz => Or.inr ⟨hl.le,h hl z hz⟩) hb N
end Join
end Frame

theorem Domain.sharp_low (D : Domain p ℓ) (hl : ℓ≤3/4) :
    ∃ (F : Frame p ℓ) (z : ℝ), F.Join z ∧
    ∀ β>0, ∀ N : ℕ, IsGreatest (Outer.ratios p ℓ β N) (F.amp z β^(2*N)) := by
  obtain ⟨F⟩ := D.start
  obtain ⟨z,hz,_⟩ := F.junction
  exact ⟨F,z,hz,fun _ h N => hz.sharp_low hl h N⟩
end PL01.Family.PG.Transfer

