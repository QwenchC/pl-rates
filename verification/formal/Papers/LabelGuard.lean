import Papers.ArcCount
/-! Finite expression language for a timed segment with specified endpoints. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain)
variable {k m n : ℕ}
namespace Test
omit [Fintype ι]

def Check (P : Arena E ι) (s t : ℝ) (x y : E) (X : ℝ → E) :=
  X s=x ∧ X t=y ∧
  (∀ i, ∀ q ∈ Icc s t, P.slack i q (X q) ≤ 0) ∧
  ∀ u v, s ≤ u → u ≤ v → v ≤ t → ‖X v-X u‖ ≤ v-u

def Trip (P : Arena E ι) (s t : ℝ) (x y : E) := ∃ X, Check P s t x y X

def constant (x : E) (_ : ℝ) := x
def ray (x e : E) (s q : ℝ) := x+(q-s) • e
def bent (P : Arena E ι) (x e f : E) (s d q : ℝ) :=
  x+(stroke P.a P.l d e f q-stroke P.a P.l d e f s)

def Straight (P : Arena E ι) (s t : ℝ) (x y : E) :=
  (s=t ∧ Check P s t x y (constant x)) ∨
    ∃ e : E, ‖e‖=1 ∧ Check P s t x y (ray x e s)

def Single (P : Arena E ι) (s t : ℝ) (x y : E) :=
  Straight P s t x y ∨ ∃ d, 0 < d ∧ P.a*(P.a-P.l)*t^2 ≤ d ∧
    ∃ e f : E, Ortho e f ∧ Check P s t x y (bent P x e f s d)

def Form (P : Arena E ι) : ℕ → ℝ → ℝ → E → E → Prop
  | 0,s,t,x,y => s=t ∧ Check P s t x y (constant x)
  | k+1,s,t,x,y => (s=t ∧ Check P s t x y (constant x)) ∨
    ∃ u v a b, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧
      Form P k s u x a ∧ Single P u v a b ∧ Form P k v t b y

def Formula (P : Arena E ι) (k : ℕ) :=
  ∃ p t y, 0 ≤ p ∧ p ≤ t ∧ t ≤ P.T ∧
    Check P 0 p P.x P.x (constant P.x) ∧ Straight P p t P.x y ∧ Form P k t P.T y P.y

lemma from_route (h : P.Route X 0) (h0 : 0 ≤ s) (he : t ≤ P.T) :
    Check P s t (X s) (X t) X := by
  refine ⟨rfl,rfl,fun i q hq => h.2.2.2 i q (Icc_subset_Icc h0 he hq),?_⟩
  intro u v hu huv hv
  have hl := h.2.2.1 u ⟨h0.trans hu,huv.trans (hv.trans he)⟩ v ⟨(h0.trans hu).trans huv,hv.trans he⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hl

lemma Check.other (h : Check P s t x y X) (hst : s ≤ t) (he : EqOn Y X (Icc s t)) :
    Check P s t x y Y := by
  refine ⟨(he (left_mem_Icc.mpr hst)).trans h.1,(he (right_mem_Icc.mpr hst)).trans h.2.1,?_,?_⟩
  · intro i q hq
    rw [he hq];exact h.2.2.1 i q hq
  intro u v hu huv hv
  rw [he (show v ∈ Icc s t from ⟨hu.trans huv,hv⟩),he (show u ∈ Icc s t from ⟨hu,huv.trans hv⟩)]
  exact h.2.2.2 u v hu huv hv

lemma Check.point (h : Check P s s x y X) : Check P s s x y (constant x) := by
  apply h.other le_rfl
  intro q hq
  rw [mem_Icc.mp hq |>.2.antisymm (mem_Icc.mp hq).1];exact h.1.symm

lemma Check.straight (h : Check P s t x y X) (hst : s ≤ t)
    (hL : s=t ∨ StepLine X s t) : Straight P s t x y := by
  rcases hL with rfl|⟨e,he,hd⟩
  · exact .inl ⟨rfl,h.point⟩
  refine .inr ⟨e,he,h.other hst ?_⟩
  intro q hq
  rw [ray,← hd q hq,h.1,add_sub_cancel]

end Test

end PL01.Family.Interp.Billiard
