import Papers.KeelSame
import Papers.KeelWall
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
def realPoint (R : Schedule N) (Z : Mat N) (G : Ix N → E) (i : ℕ) :=
  R.δ • (tipAt (R.plan Z) G i-spread G i)

def recordAt (R : Schedule N) (Z : Mat N) (G : Ix N → E) (i : ℕ) :=
  (R.δ • tipAt (R.plan Z) G i,R.ht i)

def Lower (R : Schedule N) (M₀ : Alg E) :=
  ∃ f : Smooth E,Model (R.δ^2) f ∧ f.f 0=1 ∧ R.prize≤f.f (query f M₀ N)

structure Prefix (R : Schedule N) (C : Steps.Sheet E R.δ) (M₀ : Alg E)
    (W : Submodule ℝ E) (k l n : ℕ) (Z : Mat N) (G : Ix N → E) : Prop where
  age : n<N
  hz : R.safe Z
  frame : Models (R.mat Z) G n
  axes : C.P=entered G n
  walls : C.H=covers R Z G n
  log : Steps.History C M₀ W k l n
  zero : C.opt 0=recordAt R Z G 0
  hit : ∀ i≤ n,C.opt (query C.fn M₀ i)=recordAt R Z G i
  proj : ∀ i≤ n,query C.fn M₀ i-realPoint R Z G i ∈ C.Pᗮ

variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

omit [FiniteDimensional ℝ E] in section
lemma same_mark (he : Same Z Z' n) (hn : n≤N)
    (hf : ∀ i≤ n,spread H i=spread G i) (hi : i≤ n) :
    recordAt R Z' H i=recordAt R Z G i := by rw [recordAt,recordAt,he.tip R hn hf hi]
lemma same_loc (he : Same Z Z' n) (hn : n≤N)
    (hf : ∀ i≤ n,spread H i=spread G i) (hi : i≤ n) :
    realPoint R Z' H i=realPoint R Z G i := by
  rw [realPoint,realPoint,he.tip R hn hf hi,hf _ hi]

lemma add_walls (he : Same Z Z' n) (hn : n≤N)
    (hf : ∀ i≤ n,spread H i=spread G i) (R : Schedule N) :
    covers R Z' H (n+1)=insert (spread H (n+1),plane R Z' H (n+1)) (covers R Z G n) := by
  ext w
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases hi.eq_or_lt with h|h
    · rw [h];exact Set.mem_insert _ _
    have h' := Nat.le_of_lt_succ h
    exact Or.inr ⟨i,h',by rw [he.wall R hn hf h',hf _ h']⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨n+1,le_rfl,rfl⟩
  exact ⟨i,by omega,by rw [he.wall R hn hf hi,hf _ hi]⟩
end

lemma sheet_hit (hp : C.P=entered G n) (hw : C.H=covers R Z G n)
    (hz : R.safe Z) (h : Models (R.mat Z) G n) (hn : n<N) (hi : i≤ n)
    (hx : x-realPoint R Z G i∈C.Pᗮ) : C.opt x=recordAt R Z G i := by
  refine C.hit (U:=spread G i) (r:=plane R Z G i) ?_ ?_ (on_plane _ _ _ _) hx
  · rw [Steps.Sheet.points,hp,hw]
    exact feasible hz h hn hi
  rw [hw]
  exact ⟨i,hi,rfl⟩

end PL01.Family.Coin.Fixed.Core.Star.Play
