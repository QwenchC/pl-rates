import Papers.TrailOffer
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

omit [CompleteSpace E]
lemma Perp.add (h : Perp Z A) (k : Perp Z B) : Perp Z (A+B) :=
  fun w hw => by rw [inner_add_right,h _ hw,k _ hw,add_zero]
lemma Perp.sub (h : Perp Z A) (k : Perp Z B) : Perp Z (A-B) :=
  fun w hw => by rw [inner_sub_right,h _ hw,k _ hw,sub_zero]
lemma Perp.smul (h : Perp Z A) (a : ℝ) : Perp Z (a • A) :=
  fun w hw => by rw [real_inner_smul_right,h _ hw,mul_zero]
lemma Perp.zero (Z : Set E) : Perp Z 0 := fun _ _ => inner_zero_right _

namespace Basis
variable (b : Basis Z A B C x y s c)
include b
lemma ba : ⟪B,A⟫=s := (real_inner_comm _ _).trans b.ab
lemma ca : ⟪C,A⟫=0 := (real_inner_comm _ _).trans b.ac
lemma cb : ⟪C,B⟫=0 := (real_inner_comm _ _).trans b.bc
lemma ea : EA A= -x/2 := by rw [EA,b.aa]
lemma orth (w : Bid) (l : ℝ) : Perp Z (w.lift A B l) :=
  (b.az.smul _).add ((b.az.smul _).add (b.bz.smul _))
lemma dotA (w : Bid) (l : ℝ) : ⟪A,w.lift A B l⟫=l*x+w.i*x+w.j*s := by
  simp only [Bid.lift,Bid.vec,inner_add_right,real_inner_smul_right,b.aa,b.ab]
  ring
lemma dotB (w : Bid) (l : ℝ) : ⟪B,w.lift A B l⟫=l*s+w.i*s+w.j*y := by
  simp only [Bid.lift,Bid.vec,inner_add_right,real_inner_smul_right,b.ba,b.bb]
  ring
lemma dotC (w : Bid) (l : ℝ) : ⟪C,w.lift A B l⟫=0 := by
  simp [Bid.lift,Bid.vec,inner_add_right,real_inner_smul_right,b.ca,b.cb]
end Basis

end Coin.Trails
end PL01.Family
