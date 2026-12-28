import Papers.RoofRisks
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

open Coin.Fixed
variable {δ : ℝ} {m : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

lemma read_table (A : Table) (i : ℕ) :
    Measurable (fun z : Fin i → ℝ × E => strategy A (List.ofFn z)) := by
  simp only [strategy,Coin.Fixed.place,List.length_ofFn]
  apply Finset.measurable_sum
  intro j hj
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left (Finset.mem_range.mp hj),
    Option.getD_some]
  fun_prop

lemma mix (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2)) (hr : r ∈ values p N m) :
    r ∈ risks E p N := by
  obtain ⟨A,c,hc,hq,h⟩ := hr
  have hs : 0 ≤ r := by
    obtain ⟨F,hF,h0,_⟩ := resistance hn hd he (E:=Coin.Finite.Space (N+1))
      (by simp [Coin.Finite.Space])
    apply le_trans _ (h _ _ hF h0)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hF.2.2.1 (mem_range_self _))
  let μ := Measure.sum (fun i => ENNReal.ofReal (c i) • Measure.dirac i)
  refine ⟨hs,Fin m,inferInstance,μ,fun i => strategy (A i),⟨?_⟩,?_,?_⟩
  · simp only [μ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
      measure_univ,smul_eq_mul,mul_one,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg
        (fun i _ => hc i),hq,ENNReal.ofReal_one]
  · exact fun i _ => measurable_from_prod_countable_right fun j => read_table (A j) i
  intro F hF h₀
  simp only [μ,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,tsum_fintype,
    execution,smul_eq_mul,←ENNReal.ofReal_mul (hc _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hc i) (hF.2.2.1 (mem_range_self (site F (A i) N))))]
  exact ENNReal.ofReal_le_ofReal (h E F hF h₀)

lemma finite_upper (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2)) (hr : r ∈ values p N m) :
    random p N ≤ r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  exact csInf_le ⟨0,fun _ h => h.1⟩ (mix hn hd he hr)

end PL01.Family.Oracle.Ill.Roof
