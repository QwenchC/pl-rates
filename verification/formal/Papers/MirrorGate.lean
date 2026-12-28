import Papers.MirrorEnd
import Papers.MirrorRic
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

def mark (B : Seed p ℓ β L) := 2*B.z/(1+B.z^2)
def gate (B : Seed p ℓ β L) := B.blend (fun _ => mark B)
def Tests (B : Seed p ℓ β L) (c : ℝ) :=
  ∀ t∈B.arcSet, Signs B c (constant B c (mark B)) t

lemma mark_pos (B : Seed p ℓ β L) : 0< mark B := by
  have := B.run.hz
  unfold mark
  positivity

theorem radial (D : B.Radial) (h : Tests B (gate B)) :
    ∃ T,B.Ric T (B.blend T) := by
  have hc : B.S B.z < gate B := D.large (T:=fun _ => mark B) (mark_pos _)
  have he := final_eq D.unit hc (mark_pos B) (h _ B.last_mem).den
  have eq : B.blend (ray B (gate B) (mark B))=gate B := by
    rw [blend,exitCost,U,he];rfl
  refine ⟨ray B (gate B) (mark B),?_⟩
  rw [eq]
  exact ric D.unit hc h

theorem straight (D : B.Straight) (h : Tests B 1) :
    ∃ T,B.Ric T 1 := ⟨_,ric D.unit D.unit h⟩

end PL01.Family.PG.Transfer.Seed.Mirror
