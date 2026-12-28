import Papers.ReturnHigh
/-! IV. Reduction of the all-horizons statement to the two interval
certificates. The polynomial certificate is discharged in the kernel. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Frame
variable (F : Frame p ℓ)

def LowSigns (z : ℝ) :=
  (∀ B : Seed p ℓ (F.rβ z) (F.rL z), B.Radial → B.z=z → B.S (-z)=F.α z →
    B.F (-z)=z*F.d z → ∃ T,B.Ric T (B.blend T)) ∧
  (∀ B : Seed p ℓ (F.sβ z) (F.sL z), B.Straight → B.z=z → B.v=F.o z/z →
    ∃ T,B.Ric T 1)

def HighSigns (z : ℝ) :=
  (∀ B : Seed p ℓ (F.rβ z) (F.rL z), B.Radial → B.z=z → B.S (-z)=F.α z →
    B.F (-z)=z*F.d z → B.integral B.tiltMap (F.rL z)≤F.rL z-B.exitCost B.tiltMap) ∧
  (∀ B : Seed p ℓ (F.sβ z) (F.sL z), B.Straight → B.z=z → B.v=F.o z/z →
    B.integral B.tiltMap B.initial≤B.initial)

def Checks (t : ℝ) :=
  ∀ z∈Ioo (0:ℝ) t,(ℓ≤3/4 ∧ F.LowSigns z) ∨ (3/4≤ℓ ∧ F.HighSigns z)

namespace Join
variable {F} (j : F.Join t)
include j
theorem funded (h : F.Checks t) : F.Funded t := by
  intro z hz
  have D := j.spot (Ioo_subset_Icc_self hz)
  rcases h z hz with ⟨_,hl⟩|⟨he,hr⟩
  · constructor
    · intro B A e f g
      obtain ⟨T,hT⟩ := hl.1 B A e f g
      exact A.of_ric hT
    intro B A e f
    obtain ⟨T,hT⟩ := hl.2 B A e f
    exact A.of_ric hT
  constructor
  · intro B A e f g
    exact Seed.Bend.round_legal (e.symm ▸ D) he A (hr.1 B A e f g)
  intro B A e f
  exact Seed.Bend.straight_legal (e.symm ▸ D) he A (hr.2 B A e f)

theorem full (h : F.Checks t) (hb : 0<β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (F.amp t β^(2*N)) :=
  j.sharp (j.funded h) hb N
end Join
end Frame
end PL01.Family.PG.Transfer
