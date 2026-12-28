import Papers.ReedChecks
import Papers.TileCover
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

def Quad (f : ℝ → ℝ) : Prop :=
  ∀ a b t, f (a+(b-a)*t)=(1-t)^2*f a+t*(1-t)*(4*f (1/2*(a+b))-f b-f a)+t^2*f b

lemma Quad.test (hf : Quad f) (hx : x∈Icc a b) (h₁ : 0≤f a)
    (h₂ : 0≤4*f (1/2*(a+b))-f b-f a) (h₃ : 0≤f b) : 0≤f x := by
  obtain ⟨s,hs,he⟩ := Tile.affinely hx.1 hx.2
  rw [←he,hf]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₁)
    (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) h₂)) (mul_nonneg (sq_nonneg _) h₃)

lemma Quad.zero (hf : Quad f) (hx : x∈Icc 0 b) (h₁ : 0≤f 0)
    (h₂ : 0≤4*f (1/2*b)-f b-f 0) (h₃ : 0≤f b) : 0≤f x :=
  hf.test hx h₁ (by rw [zero_add];exact h₂) h₃

lemma Quad.add (hf : Quad f) (hg : Quad X) : Quad (fun s => f s+X s) := by
  intro a b t
  dsimp only
  rw [hf,hg]
  ring

lemma Quad.sub (hf : Quad f) (hg : Quad X) : Quad (fun s => f s-X s) := by
  intro a b t
  dsimp only
  rw [hf,hg]
  ring

lemma Quad.scale (hf : Quad f) (c : ℝ) : Quad (fun s => c*f s) := by
  intro a b t
  dsimp only
  rw [hf]
  ring

lemma Quad.mul (hf : Quad f) (c : ℝ) : Quad (fun s => f s*c) := by
  intro a b t
  dsimp only
  rw [hf]
  ring

def First (f : ℝ → ℝ) : Prop :=
  ∀ a b t, f (a+(b-a)*t)=(1-t)*f a+t*f b

lemma First.prod (hf : First f) (hg : First X) : Quad (fun s => f s*X s) := by
  intro a b t
  dsimp only
  have eq : (1:ℝ)/2*(a+b)=a+(b-a)*(1/2) := by ring
  rw [hf,hg,eq,hf,hg]
  ring

lemma First.quad (hf : First f) : Quad f := by
  simpa only [mul_one] using hf.prod (X:=fun _ => 1) (by intro a b t;ring)

lemma First.sq (hf : First f) : Quad (fun s => f s^2) := by
  simpa only [pow_two] using hf.prod hf

lemma First.mul (hf : First f) (c : ℝ) : First (fun s => f s*c) := by
  intro a b t
  dsimp only
  rw [hf]
  ring

lemma First.scale (hf : First f) (c : ℝ) : First (fun s => c*f s) := by
  intro a b t
  dsimp only
  rw [hf]
  ring

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
