import Papers.TrailBasis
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

structure Tilt (a x y s c k J : ℝ) : Prop where
  a₀ : 0 < a
  s₀ : 0 ≤ s
  c₀ : 0 < c
  x₀ : s < x
  y₀ : s < y
  det : 0 < x*y-s^2
  k₀ : 0 ≤ k
  energy : 0 ≤ 1-a*(x/2+y+k*s)
  speed : (x+y-2*s)/(x*y-s^2)+1/c ≤ 1/2
  loss : x/2+y+k*s+c/2 ≤ J

namespace Tilt

def weight (x y s l : ℝ) := min (l*(x-s)/(x+y-2*s)) 1
def bid (x y s l : ℝ) : Bid :=
  let j := weight x y s l
  ⟨1-j,j,-x/2-l*s-j*(y-s)⟩

variable (p : Tilt a x y s c k J)
include p
lemma weights (hl : 0 ≤ l) :
    weight x y s l ∈ Icc (0:ℝ) 1 ∧
    weight x y s l ≤ l ∧
    weight x y s l*(x+y-2*s) ≤ l*(x-s) ∧
    (1-weight x y s l)*(l*(x-s)-weight x y s l*(x+y-2*s))=0 := by
  have hd : 0 < x+y-2*s := by linarith only [p.x₀,p.y₀]
  have h : l*(x-s)/(x+y-2*s) ≤ l := by
    rw [div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith only [p.y₀]) hl
  refine ⟨⟨le_min (div_nonneg (mul_nonneg hl (sub_nonneg.mpr p.x₀.le)) hd.le) zero_le_one,
    min_le_right _ _⟩,(min_le_left _ _).trans h,(le_div_iff₀ hd).mp (min_le_left _ _),?_⟩
  unfold weight
  rcases le_total (l*(x-s)/(x+y-2*s)) 1 with he|he
  · rw [min_eq_left he,div_mul_cancel₀ _ hd.ne',sub_self,mul_zero]
  · rw [min_eq_right he,sub_self,zero_mul]

lemma heights (hl : l ∈ Icc (0:ℝ) (1+k)) :
    -x/2-y-k*s ≤ (bid x y s l).e ∧ (bid x y s l).e ≤ 0 ∧
      level a (bid x y s l).e ∈ Icc (0:ℝ) 1 := by
  have hh := (p.weights hl.1).1
  have he : -x/2-y-k*s ≤ (bid x y s l).e := by
    simp only [bid]
    linarith only [mul_le_mul_of_nonneg_right hl.2 p.s₀,
      mul_le_mul_of_nonneg_right hh.2 (sub_nonneg.mpr p.y₀.le)]
  have hf : (bid x y s l).e ≤ 0 := by
    simp only [bid]
    linarith only [p.x₀,p.s₀,mul_nonneg hl.1 p.s₀,mul_nonneg hh.1 (sub_nonneg.mpr p.y₀.le)]
  refine ⟨he,hf,?_,?_⟩ <;> unfold level
  · linarith only [mul_le_mul_of_nonneg_left he p.a₀.le,p.energy]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos p.a₀.le hf]

def drift (x y s c : ℝ) (A B C : E) :=
  ((y-s)/(x*y-s^2)) • A+((x-s)/(x*y-s^2)) • B+(1/c) • C

omit [CompleteSpace E] in
lemma geometry (b : Basis Z A B C x y s c) :
    let v := drift x y s c A B C
    Perp Z v ∧ ⟪A,v⟫=1 ∧ ⟪B,v⟫=1 ∧ ⟪C,v⟫=1 ∧ ‖v‖^2 ≤ 1/2 := by
  let v := drift x y s c A B C
  have ha : ⟪A,v⟫=1 := by
    simp only [v,drift,inner_add_right,real_inner_smul_right,b.aa,b.ab,b.ac]
    rw [mul_zero,add_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff p.det.ne']
    ring
  have hb : ⟪B,v⟫=1 := by
    simp only [v,drift,inner_add_right,real_inner_smul_right,b.ba,b.bb,b.bc]
    rw [mul_zero,add_zero,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff p.det.ne']
    ring
  have hc : ⟪C,v⟫=1 := by
    simp only [v,drift,inner_add_right,real_inner_smul_right,b.ca,b.cb,b.cc]
    field_simp [p.c₀.ne']
    ring
  refine ⟨((b.az.smul _).add (b.bz.smul _)).add (b.cz.smul _),ha,hb,hc,?_⟩
  rw [←real_inner_self_eq_norm_sq]
  change ⟪((y-s)/(x*y-s^2)) • A+((x-s)/(x*y-s^2)) • B+(1/c) • C,v⟫ ≤ _
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,ha,hb,hc]
  rw [mul_one,mul_one,mul_one,←add_div,show (y-s)+(x-s)=x+y-2*s by ring]
  exact p.speed
end Tilt

end Coin.Trails
end PL01.Family
