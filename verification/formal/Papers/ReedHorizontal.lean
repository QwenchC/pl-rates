import Papers.ReedQuad
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

set_option maxHeartbeats 1800000
lemma hleft : Quad (fun m => left q ℓ x a b m 0) := by
  unfold left
  dsimp only
  apply First.prod <;> intro i j t <;> ring

lemma hcross : Quad (fun m => cross q ℓ x a b m 0) := by
  unfold cross
  dsimp only
  apply Quad.add
  · apply First.prod <;> intro i j t <;> ring
  apply Quad.scale
  apply Quad.sub
  · apply First.prod <;> intro i j t <;> ring
  apply First.quad
  intro i j t
  ring

lemma hright : First (right q ℓ x a b) := by
  intro i j t
  unfold right
  ring

lemma horizontal (q ℓ x a b j k r t : ℝ) :
    Quad (fun m => polar q ℓ x a b m 0 j k r t) := by
  simp only [polar,core,zero_mul,zero_add]
  apply Quad.add
  · apply Quad.add
    · exact (((hleft.scale _).mul _).mul _)
    exact (hcross.mul _).mul _
  exact (((hright.quad.scale _).mul _).mul _).mul _

structure Three (q ℓ x a b m u : ℝ) : Prop where
  ll : 0≤ LL q ℓ x a b m u
  lr : 0≤ LR q ℓ x a b m u
  rr : 0≤ RR q ℓ x a b m u

lemma Line.three (H : Line q ℓ p x h) (hm : m∈Icc q 1) :
    Three q ℓ x (flat q x h) (1-x) m 0 :=
  ⟨(horizontal _ _ _ _ _ _ _ _ _).test hm H.LLA H.LLB H.LLC,
   (horizontal _ _ _ _ _ _ _ _ _).test hm H.LRA H.LRB H.LRC,
   (horizontal _ _ _ _ _ _ _ _ _).test hm H.RRA H.RRB H.RRC⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
