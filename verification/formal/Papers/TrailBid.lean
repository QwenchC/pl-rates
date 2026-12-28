import Papers.TrailAxes
import Papers.TrailRoot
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

variable {x b j h P Q R g k J τ p : ℝ} {T : Set ℝ} {Z : Set E} {L : Set (E × ℝ)}

def proposal (x m g j h : ℝ) : Bid := ⟨j,1-j,star x m g+j*m+h⟩
def endpoint (x m g : ℝ) : Bid := ⟨0,1,star x m g⟩

def walls (A B C : E) (x m g l j h : ℝ) : Set (E × ℝ) :=
  let w := proposal x m g j h
  {origin A,(B,star x m g+m),(C,star x m g),(w.vec A B,w.e+⟪w.vec A B,w.lift A B l⟫)}

omit [CompleteSpace E]

lemma coordinates (f : Axes Z A B C x m) (z : Root x m R g l j h) :
    let w := proposal x m g j h
    let Y := w.lift A B l
    ⟪A,Y⟫=x+m+g-j*m-h+alloc R g m j ∧ ⟪B,Y⟫=(1-j)*m ∧ ⟪C,Y⟫=0 := by
  simp only [f.dotA,f.dotB,f.dotC,proposal]
  exact ⟨by linarith only [z.line],by ring,trivial⟩

lemma axis_coordinates (f : Axes Z A B C x m) (g u : ℝ) :
    let w := endpoint x m g
    let Y := w.lift A B u
    ⟪A,Y⟫=u*x ∧ ⟪B,Y⟫=m ∧ ⟪C,Y⟫=0 := by
  simp [f.dotA,f.dotB,f.dotC,endpoint]

structure Bridge (δ x m R g b d τ : ℝ) : Prop extends Long x m R g b where
  wave : Wave (δ^2) d (level (δ^2) (star x m g)) τ ((R-g)/x-b/m)
    ((R-g)^2/x+b^2/m) (R-g)
  vel : 2/x+1/m ≤ 1/2+τ

lemma Bridge.fit (w : Bridge δ x m R g b d τ) (f : Axes Z A B C x m)
    (l j h : ℝ) (hr : r ∈ Icc (0:ℝ) (R-g))
    (he : e ∈ Icc (star x m g) 0) (hy : x ≤ ⟪A,Y⟫) (ho : Perp Z Y)
    (ha : r ≤ e-(-x/2+x-⟪A,Y⟫)) (hb : star x m g+m-⟪B,Y⟫ ≤ e)
    (hc : R-g-r ≤ e-(star x m g-⟪C,Y⟫))
    (ht : let z := proposal x m g j h
          let t := e-(z.e+⟪z.vec A B,z.lift A B l⟫-⟪z.vec A B,Y⟫)
          0 ≤ t ∧ j*r-(1-j)*b ≤ t) :
    fits (δ^2) A Z (walls A B C x m g l j h) Y e := by
  have eh : level (δ^2) e ∈ Icc (level (δ^2) (star x m g)) 1 := by
    unfold level
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left he.1 (sq_nonneg _)),
      by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) he.2]⟩
  apply f.valid w.wave w.vel eh hr (f.aa.le.trans hy) ho
  intro u hu
  simp only [walls,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · simp only [Pays,origin,f.ea,f.aa,drift,bend,f.first]
    exact ⟨le_rfl,by linarith only [ha,hr.1],ha⟩
  · simp only [Pays,drift,bend,f.second]
    exact ⟨le_rfl,hb,by linarith only [hb,w.b₀]⟩
  · simp only [Pays,drift,bend,f.third]
    exact ⟨le_rfl,by linarith only [hc,hr.2],hc⟩
  · simp only [Pays,drift,bend,Bid.vec,proposal,inner_add_left,real_inner_smul_left,
      f.first,f.second] at ht ⊢
    exact ⟨le_of_eq (by ring),sub_nonneg.mp ht.1,by linarith only [ht.2]⟩

end Coin.Trails
end PL01.Family
