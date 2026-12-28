import Papers.TrailTilt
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

variable {x y s c J : ℝ} {T : Set ℝ} {r₀ : ℝ → Bid} {Z : Set E} {L : Set (E × ℝ)}
variable {k : ℝ}

namespace Tilt
def walls (A B C : E) (x y s k : ℝ) : Set (E × ℝ) :=
  {w | (∃ u ∈ Icc (0:ℝ) 1,
    w=((1-u) • A+u • B,(1-u)*(-x/2+x)+u*(-x/2+s))) ∨
    w=(C,-x/2-y-k*s)}

omit [CompleteSpace E]
variable (p : Tilt a x y s c k J) (b : Basis Z A B C x y s c)
include p b

lemma slacks (hl : 0 ≤ l) :
    let w := bid x y s l
    let Y := w.lift A B l
    ⟪A,A⟫ ≤ ⟪A,Y⟫ ∧
    -x/2+x-⟪A,Y⟫ ≤ w.e ∧ -x/2+s-⟪B,Y⟫=w.e ∧
    (1-weight x y s l)*(w.e+⟪A,Y⟫-(-x/2+x))=0 := by
  obtain ⟨hj,hv,hh,h₀⟩ := p.weights hl
  simp only [b.aa,b.dotA,b.dotB,bid]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hv (p.s₀.trans p.x₀.le),mul_nonneg hj.1 p.s₀],by linarith only [hh],by ring,
    by linarith only [h₀]⟩

lemma active (hl : 0 ≤ l) :
    let w := bid x y s l
    (w.vec A B,w.e+⟪w.vec A B,w.lift A B l⟫) ∈ walls A B C x y s k := by
  let w := bid x y s l
  let j := weight x y s l
  let Y := w.lift A B l
  refine Or.inl ⟨j,(p.weights hl).1,Prod.ext rfl ?_⟩
  change w.e+⟪(1-j) • A+j • B,Y⟫=_
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  obtain ⟨_,_,he,h₀⟩ := p.slacks b hl
  change -x/2+s-⟪B,Y⟫=w.e at he
  change (1-j)*(w.e+⟪A,Y⟫-(-x/2+x))=0 at h₀
  change _=(1-j)*(-x/2+x)+j*(-x/2+s)
  linear_combination h₀-j*he

lemma feasible (hl : l ∈ Icc (0:ℝ) (1+k)) :
    let w := bid x y s l
    fits a A Z (walls A B C x y s k) (w.lift A B l) w.e := by
  let w := bid x y s l
  obtain ⟨ho,ha,hb,hc,hs⟩ := p.geometry b
  obtain ⟨hy,hw,he,_⟩ := p.slacks b hl.1
  obtain ⟨h₀,_,hh⟩ := p.heights hl
  refine (flat p.a₀ hh hs (show 0 ≤ ⟪A,drift x y s c A B C⟫ from zero_le_one.trans ha.ge)).fits hy
    (b.orth w l) ho (Perp.zero _) ?_
  rintro _ (⟨u,hu,rfl⟩|rfl)
  · simp only [Pays,inner_add_left,real_inner_smul_left,ha,hb,inner_zero_right]
    have hi := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hu.2)
    have hj := congrArg (fun v => u*v) he
    constructor
    · exact le_of_eq (by ring)
    · constructor <;> linarith only [hi,hj]
  · simp only [Pays,hc,b.dotC,inner_zero_right]
    exact ⟨le_rfl,by linarith only [h₀],by linarith only [h₀]⟩
end Tilt

end Coin.Trails
end PL01.Family
