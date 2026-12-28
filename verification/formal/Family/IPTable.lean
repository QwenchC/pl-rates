import Family.IPStrict
/-! Fixed-coefficient first order methods and strict feasible references. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace Table
open Polynomial
variable {n : ℕ} {a m t : ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}


def Matches (A : Fin (n+1) → Fin (n+1) → ℝ) (d : Fin (n+1) → Site E) :=
  ∀ i, (d i).x=(d 0).x - ∑ j ∈ Finset.Iio i, A i j • (d j).g

def recursor (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1))
    (v : (j : Fin (n+1)) → j < i → ℝ[X]) : ℝ[X] :=
  1-X*∑ j ∈ (Finset.Iio i).attach, C (A i j.val)*(v j.val (Finset.mem_Iio.mp j.property))

def poly (A : Fin (n+1) → Fin (n+1) → ℝ) : Fin (n+1) → ℝ[X] :=
  wellFounded_lt.fix (C:=fun _ => ℝ[X]) (recursor A)

lemma poly_eq (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) :
    poly A i = 1-X*∑ j ∈ Finset.Iio i, C (A i j)*poly A j := by
  unfold poly
  rw [WellFounded.fix_eq]
  exact congrArg (fun v : ℝ[X] => 1-X*v) (Finset.sum_attach (Finset.Iio i)
    (fun j => C (A i j)*poly A j))
 
lemma evaluation (A : Fin (n+1) → Fin (n+1) → ℝ) (i : Fin (n+1)) (x : ℝ) :
    (poly A i).eval x = 1-x*∑ j ∈ Finset.Iio i, A i j*(poly A j).eval x := by
  rw [poly_eq A i]
  simp only [eval_sub,eval_mul,eval_finsetSum,eval_one,eval_X,eval_C]

lemma eval_start (A : Fin (n+1) → Fin (n+1) → ℝ) (x : ℝ) : (poly A 0).eval x = 1 := by
  have he : Finset.Iio (0 : Fin (n+1)) = ∅ := by
    ext j
    simp only [Finset.mem_Iio,Finset.notMem_empty,iff_false]
    exact not_lt_of_ge (Fin.zero_le j)
  rw [evaluation,he]
  simp

lemma scalar_choice (A : Fin (n+1) → Fin (n+1) → ℝ) (ha : 0 < a) :
    ∃ σ ∈ Ioo (a/(1+a)) 1, ∀ i, (poly A i).eval σ ≠ 0 := by
  have h (i : Fin (n+1)) : poly A i ≠ 0 := by
    intro he
    have hh := evaluation A i 0
    simp [he] at hh
  let B (i : Fin (n+1)) := {x : ℝ | (poly A i).IsRoot x}
  have hf : (⋃ i ∈ univ, B i).Finite :=
    finite_univ.biUnion (fun i _ => Polynomial.finite_setOfPred_isRoot (h i))
  obtain ⟨σ,hσ,hb⟩ := (Ioo_infinite (show a/(1+a) < 1 by
    rw [div_lt_iff₀ (by positivity)];linarith)).exists_notMem_finite hf
  refine ⟨σ,hσ,fun i he => hb ?_⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨mem_univ i,he⟩⟩

lemma reference (A : Fin (n+1) → Fin (n+1) → ℝ) (ha : 0 < a) (hs : 0 ≤ a+m) :
    ∃ (e : Fin (n+1) → Site ℝ) (X : Fin (n+1) → ℝ → ℝ) (c : ℝ),
      0 < c ∧ Strict m c e X ∧ Walks a m e X ∧ Matches A e ∧
      0 < (e 0).val ∧ ∀ i, 0 ≤ (e i).val := by
  obtain ⟨σ,hσ,hne⟩ := scalar_choice A ha
  have h1 := sub_pos.mpr hσ.2
  let ρ := σ/(1-σ)
  have hr : a < ρ := by
    have h := (div_lt_iff₀ (by positivity : 0 < 1+a)).mp hσ.1
    unfold ρ
    rw [lt_div_iff₀ h1]
    linarith
  have hp := ha.trans hr
  let y (i : Fin (n+1)) := (1-σ)*(poly A i).eval σ
  let e := fun i => Bend.data ρ (y i)
  have hy (i : Fin (n+1)) : y i ≠ 0 := mul_ne_zero h1.ne' (hne i)
  obtain ⟨c,X,hc,hX,hS⟩ := Bend.reference ha hr hs y hy
  have val (i : Fin (n+1)) : 0 < (e i).val := by
    change 0 < ρ*(1+ρ)*‖y i‖^2/2
    have h := norm_pos_iff.mpr (hy i)
    positivity
  refine ⟨e,X,c,hc,hS,hX,?_,val _,fun i => (val i).le⟩
  have xx (i : Fin (n+1)) : (e i).x=(poly A i).eval σ := by
    change (1+ρ)*y i=_
    unfold ρ y
    field_simp
    ring
  have gg (i : Fin (n+1)) : (e i).g=σ*(poly A i).eval σ := by
    change ρ*y i=_
    unfold ρ y
    field_simp
  intro i
  rw [xx,xx,eval_start,evaluation A i]
  simp only [smul_eq_mul,gg]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {e : Fin (n+1) → Site D}
omit [CompleteSpace E]

lemma mix_sum (t : ℝ) (A : ι → ℝ) (S : Finset ι) (x : ι → E) (y : ι → D) :
    (∑ i ∈ S, A i • mix t (x i) (y i)) =
    mix t (∑ i ∈ S, A i • x i) (∑ i ∈ S, A i • y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mix];rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,ih]
    unfold mix
    rw [smul_add,smul_comm t (A i)]
    rfl

lemma Matches.combine (f : Matches A d) (g : Matches A e) (t : ℝ) :
    Matches A (mixData t d e) := by
  intro i
  change mix t (d i).x (e i).x = mix t (d 0).x (e 0).x -
    ∑ j ∈ Finset.Iio i, A i j • mix t (d j).g (e j).g
  rw [mix_sum t (A i) _ (fun j => (d j).g) (fun j => (e j).g),mix_sub,f i,g i]
