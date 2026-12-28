import Papers.ShieldChoose
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}

def scale (ε : ℝ) := 1000/ε

structure Room (ε ω R : ℝ) : Prop where
  pos : 0 < R
  tall : 10*scale ε ≤ R
  wide : 100*scale ε ≤ ω*R

lemma room (he : 0<ε) (hu : 0<ω) : ∃ R, Room ε ω R := by
  have ht : 0 < scale ε := by unfold scale;positivity
  let R := 10*scale ε+100*scale ε/ω
  refine ⟨R,by unfold R;positivity,le_add_of_nonneg_right (by positivity),?_⟩
  rw [show R=10*scale ε+100*scale ε/ω from rfl,mul_add,mul_div_cancel₀ _ hu.ne']
  exact le_add_of_nonneg_left (by positivity)

structure Arena (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (q : Data) (ε ω R : ℝ) extends Frame {(0:E)} q where
  law : Policy q ε ω
  room : Room ε ω R

namespace Arena
variable (f : Arena E q ε ω R)
def top (r : ℝ) : E × ℝ := (f.T r,q.base+⟪f.T r,f.center⟫-ε*(10+r^2))
def bill (s u y : ℝ) : E × ℝ :=
  let G := f.grad s u y
  (G,-(q.cost+30*ε)+⟪G,G⟫/2)
def plane (i r : ℝ) := comb i (origin f.A) (f.top r)
def menu : Set (E × ℝ) := {p | p=origin f.A ∨
    (∃ i ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc (0:ℝ) q.R, p=f.plane i r) ∨
    ∃ s u y, q.Root s u y ∧ p=f.bill s u y}
def tip (X U : E) (c : ℝ) := f.A+c • (X+U-f.A)
def base (X : E) (c i r : ℝ) := f.tip X (f.mix i r) c
def tilt (r : ℝ) (Y : E) := f.toFrame.slope r Y+2*r*ε
def pay (Y : E) (i r : ℝ) := aff (f.plane i r) Y

def Small (z : E) := ⟪f.A,z⟫=0 ∧ |⟪f.B,z⟫| ≤ ε ∧ |⟪f.C,z⟫| ≤ ε ∧ |⟪f.D,z⟫| ≤ ε
structure Active (Y : E) (i r : ℝ) : Prop where
  unit : i ∈ Icc (0:ℝ) 1
  range : r ∈ Icc (0:ℝ) q.R
  left : aff (origin f.A) Y ≤ f.pay Y i r
  right : ∀ s ∈ Icc (0:ℝ) q.R, aff (f.top s) Y ≤ f.pay Y i r
  sign : i < 1 → r < q.R → 0 ≤ f.tilt r Y

structure Site (Y : E) (i r : ℝ) : Prop extends f.Active Y i r where
  ball : ‖Y-f.A‖ ≤ R
  side : ⟪f.A,f.A⟫ ≤ ⟪f.A,Y⟫
  high : f.pay Y i r ≤ 0
  form : ∃ (l j : ℝ) (z : E), j ∈ Icc (0:ℝ) 1 ∧ (j < 1 → i < 1) ∧
    f.Small z ∧ Y=f.atY l j r+z

lemma top_aff (s : ℝ) (Y : E) : aff (f.top s) Y=aff (f.line s) Y-ε*(10+s^2) := by
  simp only [aff,top,Frame.line];ring
lemma bill_aff (s u y : ℝ) (Y : E) : aff (f.bill s u y) Y=aff (f.exit s u y) Y-30*ε := by
  simp only [aff,bill,Frame.exit];ring
lemma base_eq (l c i r : ℝ) (V : E) : f.base (l • f.A+V) c i r=
    f.atY (c*l) (1-c*(1-i)) r+c • V := by
  unfold base tip Frame.atY Frame.mix
  module
end Arena

end Arc.Shield

end Coin.Trails
end PL01.Family
