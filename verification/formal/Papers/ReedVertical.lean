import Papers.ReedHorizontal
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

set_option maxHeartbeats 1800000
lemma vleft : First (left q ℓ x a b 1) := by
  intro i j t
  unfold left
  ring
lemma vcross : First (cross q ℓ x a b 1) := by
  intro i j t
  unfold cross
  ring
lemma vcore : First (core q ℓ x 1) := by
  intro i j t
  unfold core
  ring
lemma vertical (q ℓ x a b j k r t : ℝ) :
    Quad (fun u => polar q ℓ x a b 1 u j k r t) := by
  simp only [polar]
  apply Quad.add
  · apply Quad.add
    · exact (((vleft.quad.scale _).mul _).mul _)
    exact (vcross.prod vcore).mul _
  exact ((vcore.sq.scale _).mul _).mul _

lemma vbottom : First (bottom q ℓ) := by
  intro i j t
  unfold bottom term rn
  ring

lemma vtop : Quad (top q ℓ) := by
  unfold top
  apply Quad.add
  · apply First.quad
    intro i j t
    unfold term rn
    ring
  apply First.prod
  · intro i j t
    unfold rn
    ring
  intro i j t
  ring

lemma vin : Quad (inlet q ℓ x a b) := by
  unfold inlet
  exact ((vtop.scale _).sub (vcore.prod vbottom)).scale _

lemma vout : Quad (outlet q ℓ x a b) := by
  unfold outlet
  apply First.prod _ vbottom
  intro i j t
  unfold core
  ring

lemma vtip : Quad (tip q ℓ x a b) := vin.sub vout
lemma vflow : Quad (flow q ℓ p x a ax b bx) :=
  ((vin.add vout).mul _).add (((vtip.mul _).mul _).mul _)

variable (H : Bend q ℓ p x a ax b bx a₀ b₀) (hu : u∈Icc 0 (limit q p))
include H hu
lemma Bend.three : Three q ℓ x a b 1 u :=
  ⟨(vertical _ _ _ _ _ _ _ _ _).zero hu H.LLA H.LLB H.LLC,
   (vertical _ _ _ _ _ _ _ _ _).zero hu H.LRA H.LRB H.LRC,
   (vertical _ _ _ _ _ _ _ _ _).zero hu H.RRA H.RRB H.RRC⟩
lemma Bend.top_sign : 0≤ tip q ℓ x a b u := vtip.zero hu H.tipA H.tipB H.tipC
lemma Bend.flow_sign : 0≤flow q ℓ p x a ax b bx u := vflow.zero hu H.odeA H.odeB H.odeC

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
