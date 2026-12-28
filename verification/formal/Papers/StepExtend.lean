import Papers.StepHistory
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {C D : Sheet E δ}

def extended (V : Submodule ℝ E) (e : E) := V ⊔ ℝ ∙ e

lemma add_sheet (C : Sheet E δ) (he : e ∈ C.Pᗮ) (hn : ‖e‖=1)
    (hu : U ∈ extended C.P e) (hw : Wall δ (U,r) (C.opt 0).1 ≤ (C.opt 0).2) :
    ∃ D : Sheet E δ, Adds C D e U r := by
  let D : Sheet E δ := {
    P := extended C.P e
    H := insert (U,r) C.H
    axes := by
      rintro _ (rfl|h)
      · exact hu
      exact mem_sup_left (C.axes _ h)
    live := by
      refine ⟨C.opt 0,mem_sup_left (C.mem _).1,(C.mem _).2.1,?_⟩
      rintro _ (rfl|h)
      · exact hw
      exact (C.mem _).2.2 _ h }
  exact ⟨D,he,hn,rfl,rfl⟩

structure Follows (C D : Sheet E δ) (M : Alg E) (n : ℕ) : Prop where
  origin : D.opt 0=C.opt 0
  start : D.fn.f 0=C.fn.f 0
  steps : ∀ i ≤ n+1, query D.fn M i=query C.fn M i
  opt : ∀ i ≤ n, D.opt (query D.fn M i)=C.opt (query C.fn M i)

lemma Adds.follows (H : Adds C D e U r) (a : NextAxis C M V e k l n)
    (hw : Wall δ (U,r) (C.opt 0).1 ≤ (C.opt 0).2)
    (hp : ∀ i≤ n, Wall δ (U,r) (C.opt (query C.fn M i)).1 ≤ (C.opt (query C.fn M i)).2) :
    Follows C D M n := by
  have h0 := H.keep (inner_zero_left _) hw
  have h i (hi : i≤ n) := H.keep (a.fresh (hi.trans (Nat.le_succ _))) (hp _ hi)
  have he (i : ℕ) (hi : i≤ n+1) : query D.fn M i=query C.fn M i :=
    Oracle.agree fun j hj => (h j (by omega)).2
  refine ⟨h0.1,congrArg Prod.fst h0.2,he,?_⟩
  intro i hi
  rw [he i (by omega)]
  exact (h i hi).1

lemma Follows.history (h : History C M W k l n) (a : NextAxis C M V e k l n)
    (u : Adds C D e U r) (f : Follows C D M n) :
    History D M (extended V e) k l (n+1) := by
  refine ⟨?_,(Oracle.Ill.Roof.extend_rank V e).trans a.size,?_,f.start.trans h.start⟩
  · rw [u.big]
    exact sup_le_sup_right a.axes _
  intro i hi
  rw [f.steps i hi]
  exact mem_sup_left (a.past i hi)


end PL01.Family.Coin.Fixed.Core.Steps
