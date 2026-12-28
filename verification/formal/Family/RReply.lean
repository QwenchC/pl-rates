import Family.RTrail
/-! The four interpolation sites in the two-query lower bound. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

/-- Squared lengths, with a small reduction common to all three axes. -/
def width (a δ : ℝ) := (4+4*a)*(1-δ)
def mid (a δ : ℝ) := (2+4*a)*(1-δ)
def first (a δ : ℝ) := width a δ/2
def last (a δ : ℝ) := first a δ + mid a δ
def full (a δ : ℝ) := last a δ + width a δ
def loss (a δ : ℝ) := width a δ + mid a δ

structure Small (a δ : ℝ) : Prop where
  root : a^2=1/2
  lo : 707/1000 ≤ a
  hi : a ≤ 708/1000
  pos : 0 < δ
  tiny : δ ≤ 1/1000

/-- X is the first query, Y is the second, M is its lifted position, Z is
the terminal lift. Its negative gradient will be orthogonal to the output. -/
structure Reply (a δ : ℝ) (A X Y M Z C v w : E) (r : ℝ) : Prop where
  size : ⟪A,A⟫ = width a δ
  sizeC : ⟪C,C⟫ = width a δ
  vlen : ⟪v,v⟫ ≤ 1/2
  wlen : ⟪w,w⟫ ≤ 1/2
  vx : ⟪X,v⟫=0
  wx : ⟪X,w⟫=0
  mx : ⟪X,M-A⟫=0
  zx : ⟪X,Z-A⟫=0
  vA : 1 ≤ ⟪A,v⟫
  wA : 1-7*δ/4 ≤ ⟪A,w⟫
  vB : 1 ≤ ⟪M-Y,v⟫
  wB : 1 ≤ ⟪M-Y,w⟫
  vC : 1-7*δ/4 ≤ ⟪C,v⟫
  wC : 1 ≤ ⟪C,w⟫
  lo : first a δ ≤ r
  hi : r ≤ last a δ
  firstB : 0 ≤ r-first a δ+⟪M-Y,A-M⟫
  queryA : (1 ≤ ⟪A,w⟫ ∧ 0 ≤ first a δ-r+⟪A,M-A⟫) ∨
    49/16 ≤ first a δ-r+⟪A,M-A⟫
  queryC : ⟪C,M-Z⟫= -width a δ
  firstC : ⟪C,A-Z⟫= -width a δ
  lastA : 49/16 ≤ first a δ-full a δ+⟪A,Z-A⟫
  lastB : 0 ≤ r-full a δ+⟪M-Y,Z-M⟫
  anchor : ⟪C,Z-C⟫=0

variable {a δ H r : ℝ} {A X Y M Z C v w : E}

lemma Small.sizes (h : Small a δ) :
    6.82 ≤ width a δ ∧ width a δ ≤ 6.84 ∧
    4.82 ≤ mid a δ ∧ mid a δ ≤ 4.84 := by
  unfold width mid
  have hz : 0 ≤ 1-δ := by linarith only [h.tiny]
  have hw := mul_le_mul_of_nonneg_right h.lo hz
  have hm := mul_le_mul_of_nonneg_right h.hi hz
  constructor
  · linarith only [hw,h.tiny]
  constructor
  · linarith only [hm,h.pos]
  constructor
  · linarith only [hw,h.tiny]
  · linarith only [hm,h.pos]

inductive Role
| start | ask | next | finish
deriving Inhabited

open Role

def pins (a δ : ℝ) (A X Y M Z C v w : E) (r : ℝ) : Role → Pin E
  | start => ⟨0,A,first a δ,v⟩
  | ask => ⟨X,A,first a δ,v⟩
  | next => ⟨Y,M,r,w⟩
  | finish => ⟨Z-C,Z,full a δ,w⟩

section
omit [CompleteSpace E]

lemma Reply.fit (p : Reply a δ A X Y M Z C v w r) (h : Small a δ) (i j : Role) :
    Fit δ (pins a δ A X Y M Z C v w r i) (pins a δ A X Y M Z C v w r j) := by
  have ht := h.sizes.2.2.1
  have hg : 49/16 ≤ full a δ-first a δ-width a δ := by
    unfold full last
    linarith only [ht]
  have hj : 0 ≤ full a δ-r-width a δ := by unfold full;linarith only [p.hi]
  cases i <;> cases j <;>
    simp only [Fit,pins,Pin.dir,sub_zero,sub_self,sub_sub_cancel,inner_sub_left A X,
      inner_zero_right,add_zero,p.vx,p.wx,p.mx,p.zx,p.firstC,p.queryC]
  all_goals first
    | exact Or.inl ⟨p.vA,le_rfl⟩
    | exact Or.inl ⟨p.vB,p.firstB⟩
    | exact Or.inl ⟨p.wB,le_rfl⟩
    | exact Or.inl ⟨p.wB,p.lastB⟩
    | exact Or.inl ⟨p.wC,le_rfl⟩
    | exact Or.inl ⟨p.wC,by linarith only [hj]⟩
    | exact Or.inr ⟨p.vC,by linarith only [hg]⟩
    | exact Or.inr ⟨p.wA,p.lastA⟩
    | exact p.queryA.imp_right (fun e => ⟨p.wA,e⟩)

lemma Reply.energies (p : Reply a δ A X Y M Z C v w r) (h : Small a δ)
    (hs : H*δ^2=1) (i : Role) :
    (pins a δ A X Y M Z C v w r i).loss ∈ Icc 0 H := by
  have he : 20 ≤ H := by
    apply le_of_mul_le_mul_right _ (pow_pos h.pos 2)
    nlinarith only [hs,h.tiny,h.pos]
  have hl := p.lo
  have hh := p.hi
  unfold last at hh
  unfold first at hh hl
  obtain ⟨s,t,u,z⟩ := h.sizes
  cases i <;> simp only [pins,mem_Icc,full,last,first] <;>
    constructor <;> linarith only [s,t,u,z,he,hl,hh]

lemma Reply.norm (p : Reply a δ A X Y M Z C v w r) (i : Role) :
    ‖(pins a δ A X Y M Z C v w r i).vel‖^2 ≤ 1/2 := by
  rw [←real_inner_self_eq_norm_sq]
  cases i <;> first | exact p.vlen | exact p.wlen
end

def value (H l : ℝ) (Y T : E) : ℝ × E := (H-l+‖T-Y‖^2/2,Y-T)




theorem Reply.realize (p : Reply a δ A X Y M Z C v w r) (h : Small a δ)
    (hs : H*δ^2=1) {x : E} (hc : ⟪C,x⟫=0) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=H ∧
      response F X=value H (first a δ) X A ∧ response F Y=value H r Y M ∧
      H-loss a δ ≤ F.f x := by
  obtain ⟨F,hF,hv⟩ := place _ h.pos hs (p.energies h hs) p.norm (p.fit h)
  refine ⟨F,hF,?_,?_,?_,?_⟩
  · have hm := (hv start).1
    have hh := p.size
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [pins,Pin.dir,sub_zero,hh,first] at hm
    linarith only [hm]
  · simpa only [pins,value,Pin.dir,neg_sub,response] using Prod.ext (hv ask).1 (hv ask).2
       (x:=(F.f X,F.g X)) (y:=(H-first a δ+‖A-X‖^2/2,-(A-X)))
  · simpa only [pins,value,Pin.dir,neg_sub,response] using Prod.ext (hv next).1 (hv next).2
       (x:=(F.f Y,F.g Y)) (y:=(H-r+‖M-Y‖^2/2,-(M-Y)))
  · have hh := hv finish
    simp only [pins,Pin.dir,sub_sub_cancel] at hh
    have hl := hF.1 (Z-C) x
    have hw := p.sizeC
    rw [real_inner_self_eq_norm_sq] at hw
    rw [hh.1,hh.2,inner_neg_left,inner_sub_right,hc,p.anchor,hw] at hl
    unfold full last first at hl
    unfold loss
    linarith only [hl]
