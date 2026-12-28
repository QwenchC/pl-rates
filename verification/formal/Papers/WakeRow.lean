import Papers.WakeOptimal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

/-- Regularity hypotheses for one row, retained in both the tangent price and
the exact primal inequality. -/
structure Priced (M : Grid ι) (δ : ℝ) (H : Vec ι) (A : Jet ι) : Prop where
  pos : 0<δ
  shape : symm M
  arc : ∃ I, Route M δ I A
  cost : A.gap=H
  paid : H≠0
  first : ∀ i,0<coef M Finset.univ i

lemma Solver.priced [Nonempty ι] {U : Vec ι} {F : Finset ι}
    (R : Solver U F H) (hf : F.Nonempty) :
    ∀ᶠ x in 𝓝 (refPt U H), 0<x.1.2 → symm x.1.1 →
      Priced x.1.1 x.1.2 (pin F x.2) (R.row x) := by
  filter_upwards [R.path,R.center.weight_pos,R.center.nontrivial hf] with x hx hp hn hd hs
  exact ⟨hd,hs,⟨_,hx.1⟩,hx.2 hs,hn,hp⟩

namespace Priced
variable (K : Priced M δ H A)
include K

lemma tp : 0<A.t := K.arc.choose_spec.tp K.pos
lemma cp : A.gap≠0 := K.cost ▸ K.paid
lemma dp : 0< total A.first := K.arc.choose_spec.total_pos K.pos K.cp

lemma exactTest (h : Gram M G) (ht : 0≤T) :
    (∃ X, Test G δ T H X) ↔ T≤A.t := by
  rw [←K.cost]
  exact K.arc.choose_spec.exact_test K.pos K.cp h (fun i => (K.first i).le) ht

lemma global (h : Gram N G) (ht : 0≤T) (hX : Test G δ T V X) :
    T^2/2≤bound δ A N V := K.arc.choose_spec.global K.pos K.cp _ h (fun i => (K.first i).le) ht hX

lemma sharp : bound δ A M H=A.t^2/2 := by
  rw [←K.cost]
  exact K.arc.choose_spec.support K.pos K.cp K.shape

lemma touching (h : Gram N G) (L : Priced N δ V B) :
    B.t^2/2≤bound δ A N V := by
  obtain ⟨_,hX⟩ := (L.exactTest h L.tp.le).mpr le_rfl
  exact K.global h L.tp.le hX
end Priced

end PL01.Family.Coin.Fixed.Core.Saddle
