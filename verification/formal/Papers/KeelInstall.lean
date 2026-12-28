import Papers.KeelEndRead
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
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

structure Addition (C D : Steps.Sheet E R.δ) (M₀ : Alg E) (n : ℕ)
    (G H : Ix N → E) (Z' : Mat N) (e : E) : Prop where
  big : Adds C D e (spread H (n+1)) (plane R Z' H (n+1))
  keeps : Steps.Follows C D M₀ n
  gram : Models (R.mat Z') H (n+1)
  old : ∀ j≤ n,spread H j=spread G j
  enter : D.P=entered H (n+1)
  walls : D.H=covers R Z' H (n+1)

namespace Prefix
variable (K : Prefix R C M₀ W k l n Z G)
include K

lemma install (a₀ : NextAxis C M₀ V e k l n) (hE : N+1≤finrank ℝ E)
    (hn : n+1<N) (he : Same Z Z' n) (hz : R.safe Z') :
    ∃ D₁ H,Addition (R:=R) C D₁ M₀ n G H Z' e := by
  obtain ⟨H,hh,hg,h₁⟩ := attach (R.pos hz) hE K.age (he.models K.age.le K.frame)
    (show e∈(entered G n)ᗮ by rw [←K.axes];exact a₀.perp) a₀.norm
  rw [←K.axes] at h₁
  have hl : spread H (n+1)∈extended C.P e := by rw [←h₁];exact old _ le_rfl
  have ht (i : ℕ) (hi : i≤ n) (x : E) (hx : C.opt x=recordAt R Z G i) :
      Wall R.δ (spread H (n+1),plane R Z' H (n+1)) (C.opt x).1≤(C.opt x).2 := by
    rw [hx,←same_mark he K.age.le hg hi]
    exact (feasible hz hh hn (i:=i) (by omega)).2.2 _ ⟨n+1,le_rfl,rfl⟩
  have h₀ := ht 0 (by omega) 0 K.zero
  obtain ⟨D,hD⟩ := add_sheet C a₀.perp a₀.norm hl h₀
  refine ⟨D,H,hD,hD.follows a₀ h₀ (fun i hi => ht i hi _ (K.hit i hi)),hh,hg,?_,?_⟩
  · rw [h₁,hD.big];rfl
  rw [hD.walls,K.walls,add_walls he K.age.le hg]

lemma progress (a₀ : NextAxis C M₀ V e k l n)
    (hn : n+1<N) (he : Same Z Z' n) (hz : R.safe Z')
    (A : Addition (R:=R) C D₁ M₀ n G H Z' e)
    (hp : query C.fn M₀ (n+1)-realPoint R Z' H (n+1)∈D₁.Pᗮ) :
    Prefix R D₁ M₀ (extended V e) k l (n+1) Z' H := by
  have hh := A.keeps
  have proj (i : ℕ) (hi : i≤ n+1) :
      query D₁.fn M₀ i-realPoint R Z' H i∈D₁.Pᗮ := by
    rw [hh.steps i hi]
    rcases hi.eq_or_lt with e|h
    · rwa [e]
    have ho := Nat.le_of_lt_succ h
    rw [same_loc he K.age.le A.old ho,A.big.big]
    exact K.keep_axis a₀ ho (K.proj _ ho) (a₀.fresh hi)
  refine ⟨hn,hz,A.gram,A.enter,A.walls,hh.history K.log a₀ A.big,?_,?_,proj⟩
  · rw [hh.origin,K.zero,same_mark he K.age.le A.old (Nat.zero_le _)]
  intro i hi
  exact sheet_hit A.enter A.walls hz A.gram hn hi (proj i hi)
end Prefix

end PL01.Family.Coin.Fixed.Core.Star.Play
