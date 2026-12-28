import Papers.ScalarOps
/-! Real coefficients, pointwise graphs and implicit descriptions on a parameter set. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

class Full (R : Subring (α → ℝ)) : Prop where
  constants : ∀ a : ℝ, (fun _ => a)∈R

instance grow_full [Full R] : Full (grow R) where
  constants := fun a => old (Full.constants (R:=R) a)

lemma Scalar.cst [Full R] (x : ℝ) : Scalar L R (fun _ => x) := .raw (Full.constants x)

lemma Scalar.congr (h : Scalar L R f) (e : ∀ z, f z=g z) : Scalar L R g := funext e ▸ h

lemma Scalar.implicit {A : α → ℝ → Prop} (h : Good L (grow R) (fun z => A z.1 z.2))
    (h1 : ∀ t, A t (f t)) (h2 : ∀ t u, A t u → f t=u) : Scalar L R f :=
  of_graph (h.iff fun z => ⟨h2 _ _,fun e => e ▸ h1 z.1⟩)

/-- Uniform definability with coefficients in the inherited ring of real functions. -/
def Map (L : Logic) (f : ℝ → ℝ) :=
  ∀ {α : Type} {R : Subring (α → ℝ)} [Full R] {u : α → ℝ}, Scalar L R u →
    Scalar L R (fun t => f (u t))

def Graph (L : Logic) (f : ℝ → ℝ) := ∀ {α : Type} {R : Subring (α → ℝ)} [Full R]
    {u v : α → ℝ}, Scalar L R u → Scalar L R v → Good L R (fun t => f (u t)=v t)

lemma map_graph {F : ℝ → ℝ} : Map L F ↔ Graph L F := by
  refine ⟨fun h {_ _ _ _ _} hu hv => (h hu).eq hv,?_⟩
  intro h _ _ _ u hu
  exact Scalar.of_graph (h hu.fst (Scalar.snd _ _))

def constants (A : Subring ℝ) (α : Type) : Subring (α → ℝ) where
  carrier := {f | ∃ a∈A, (fun _ => a)=f}
  one_mem' := ⟨1,A.one_mem,rfl⟩
  zero_mem' := ⟨0,A.zero_mem,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,A.add_mem ha hb,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,A.mul_mem ha hb,rfl⟩
  neg_mem' := by rintro _ ⟨a,ha,rfl⟩;exact ⟨_,A.neg_mem ha,rfl⟩

abbrev plain := constants ⊤ Unit
instance full_plain : Full plain where
  constants := fun a => ⟨a,trivial,rfl⟩

abbrev line := grow plain
abbrev plane := grow line

theorem graph_of_chart {F : ℝ → ℝ}
    (h : Good L plane (fun z => F z.1.2=z.2)) : Map L F := by
  apply map_graph.mpr
  intro α R _ u v hu hv
  have he : Over plain (grow (grow R)) (fun _ => ()) := by
    rintro _ ⟨a,_,rfl⟩
    exact Full.constants _
  exact hu.bind₂ hv (A:=fun _ x y => F x=y)
    (h.comp ((he.adjoin (old (last R))).adjoin (last _)))

end PL01.Family.RealSigns
