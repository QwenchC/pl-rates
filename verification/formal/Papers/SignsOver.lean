import Papers.SignIndex
/-! A finite sign test is an eventual equality for the filter of indistinguishable pairs. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

def sees (S : Finset R) (x y : α) := ∀ f∈S, tint (f.val x)=tint (f.val y)

def twins (R : Subring (α → ℝ)) : Filter (α × α) where
  sets := {U | ∃ S : Finset R, ∀ x y, sees S x y → (x,y)∈U}
  univ_sets := ⟨∅,fun _ _ _ => trivial⟩
  sets_of_superset := by rintro U V ⟨S,h⟩ e;exact ⟨S,fun x y i => e (h x y i)⟩
  inter_sets := by
    rintro U V ⟨S,h⟩ ⟨T,g⟩
    exact ⟨S∪T,fun x y i => ⟨h x y (fun _ hf => i _ (Finset.mem_union_left _ hf)),
      g x y (fun _ hf => i _ (Finset.mem_union_right _ hf))⟩⟩

def DiscreteTest (R : Subring (α → ℝ)) (f : α → β) : Prop :=
  ∀ᶠ v in twins R, f v.1=f v.2

lemma tests {f : α → β} : DiscreteTest R f ↔
    ∃ S : Finset R, ∀ x y, sees S x y → f x=f y := Iff.rfl

lemma test (f : R) : DiscreteTest R (fun x => tint (f.val x)) :=
  tests.mpr ⟨{f},fun _ _ e => e _ (Finset.mem_singleton_self _)⟩

lemma on_ring {f : α → ℝ} (h : f∈R) : DiscreteTest R (fun x => tint (f x)) := test ⟨f,h⟩

def atPoint (R : Subring (α → ℝ)) (s : α) : R →+* ℝ :=
  (Pi.evalRingHom (fun _ : α => ℝ) s).comp R.subtype

def atVar (s : α) : R[X] →+* ℝ[X] := mapRingHom (atPoint R s)

lemma test_coeff (f : R) :
    ∀ᶠ v in twins R, tint (atPoint R v.1 f)=tint (atPoint R v.2 f) := test f

lemma test_zero (f : R) :
    ∀ᶠ v in twins R, atPoint R v.1 f=0 ↔ atPoint R v.2 f=0 :=
  (test_coeff f).mono fun _ e => by rw [← tint_eq,e,tint_eq]

lemma lower (h : 0<A.natDegree) : A.eraseLead.natDegree < A.natDegree :=
  (A.eraseLead_natDegree_le).trans_lt (by omega)

lemma strip (h : atPoint R s A.leadingCoeff=0) : atVar s A=atVar s A.eraseLead := by
  have he := congrArg (atVar s) A.eraseLead_add_C_mul_X_pow
  have ht : atVar s (C A.leadingCoeff)=0 := by
    change Polynomial.map (atPoint R s) _=0
    rw [Polynomial.map_C,h,map_zero]
  rwa [map_add,map_mul,ht,zero_mul,add_zero,eq_comm] at he

lemma front (h : atPoint R s A.leadingCoeff≠0) :
    (atVar s A).natDegree=A.natDegree ∧ (atVar s A).leadingCoeff=atPoint R s A.leadingCoeff :=
  ⟨natDegree_map_of_leadingCoeff_ne_zero _ h,leadingCoeff_map_of_leadingCoeff_ne_zero _ h⟩

lemma pinpoint (A : R[X]) (s : α) : (atVar s A).natDegree ≤ A.natDegree :=
  natDegree_map_le

end PL01.Family.RealSigns
