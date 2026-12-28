import Papers.RoofRisks
import Papers.WashValues
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

def asRule (A₀ : Alg E) : Rule E :=
  ⟨A₀ [],fun u => A₀ [u],fun v => A₀ [v.1,v.2]⟩

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma forward {f : Ω → Rule E} (h : Joint f) :
    JointAt (fun a => (f a).asAlg) 2 := by
  intro i hi
  interval_cases i
  · simpa [List.ofFn_succ,Rule.asAlg,Function.comp_def] using!
      (h.first.comp (measurable_fst (α:=Ω) (β:=(Fin 0 → ℝ × E))))
  · simp only [List.ofFn_succ,List.ofFn_zero,Rule.asAlg]
    exact h.follow.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  simp only [List.ofFn_succ,List.ofFn_zero,Rule.asAlg]
  exact h.last.comp (measurable_fst.prodMk (((measurable_pi_apply _).comp measurable_snd).prodMk
    ((measurable_pi_apply _).comp measurable_snd)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma reverse (h : JointAt U 2) : Joint (fun a => asRule (U a)) := by
  constructor
  · have hm : Measurable (fun a : Ω => (a,fun i : Fin 0 => (i.elim0 : ℝ × E))) :=
      measurable_id.prodMk measurable_const
    simpa [asRule,Function.comp_def] using! (h 0 (by decide)).comp hm
  · have hm : Measurable (fun z : Ω × ℝ × E => (z.1,fun _ : Fin 1 => z.2)) :=
      measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)
    simpa [asRule,Function.comp_def,List.ofFn_succ] using (h 1 (by decide)).comp hm
  have hm : Measurable (fun z : Ω × Answer E × Answer E => (z.1,
      fun i : Fin 2 => if i=0 then z.2.1 else z.2.2)) := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro i
    by_cases hi : i=0 <;> simp only [hi,ite_true,ite_false] <;> fun_prop
  simpa [asRule,Function.comp_def,List.ofFn_succ] using (h 2 le_rfl).comp hm

omit [BorelSpace E] in
theorem equiv (p : ℝ) : risks E p 2=allRisks E p := by
  ext r
  constructor
  · rintro ⟨hr,Ω,m,μ,U,hμ,hu,h⟩
    exact ⟨hr,Ω,m,μ,fun a => asRule (U a),hμ,reverse hu,h⟩
  rintro ⟨hr,Ω,m,μ,U,hμ,hu,h⟩
  exact ⟨hr,Ω,m,μ,fun a => (U a).asAlg,hμ,forward hu,h⟩

theorem two (p : ℝ) : random p 2=full p := by
  simp only [random,full,equiv]

end PL01.Family.Oracle.Ill.Roof
