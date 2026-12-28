import Papers.DuneDesk
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Smooth E}

variable {B : Type} [MeasurableSpace B] {R : B × E → E × B}

def table (T : Fin n → Trial) : Many.Tree E (Fin n) 2 :=
  .query (fun _ => 0) measurable_const
    (.query (fun z => (T z.1).1 • (-z.2.2))
      (((measurable_of_countable fun i => (T i).1).comp measurable_fst).smul measurable_snd.snd.neg)
      (.finish (fun z => (T z.1.1).2.1 • (-z.1.2.2)+(T z.1.1).2.2 • (-z.2.2))
        ((((measurable_of_countable fun i => (T i).2.1).comp measurable_fst.fst).smul
          measurable_fst.snd.snd.neg).add
        (((measurable_of_countable fun i => (T i).2.2).comp measurable_fst.fst).smul
          measurable_snd.snd.neg))))

lemma to_desk (hF : Admissible F p 0) (h₀ : F.f 0=1) (hR : legal F ε R) (b : B)
    (T : Fin n → Trial) :
    ∃ A : Desk p ε,∀ i,F.f (Many.play F R (table T) i b)=A.loss (T i) := by
  obtain ⟨x,hx⟩ := hF.attains
  have hh : ConvexPL p F := ⟨hF.lower,hF.pl,
    ⟨by rintro _ ⟨v,rfl⟩;exact hF.nn _,fun _ h => h ⟨x,hx⟩⟩⟩
  have he (b : B) (z : E) : ‖-(R (b,z)).1-negGrad F z‖≤ε*‖negGrad F z‖ := by
    rw [negGrad,←neg_sub',norm_neg,norm_neg]
    exact hR.2 b z
  exact ⟨⟨packed F hh h₀,-(R (b,0)).1,fun t => -(R ((R (b,0)).2,t • (-(R (b,0)).1))).1,
    he b 0,fun _ => he _ _⟩,fun _ => rfl⟩

lemma lottery (T : Fin n → Trial) (C : Fin n → ℝ) (hc : ∀ i,0≤C i) (hs : ∑ i,C i=1)
    (hn : 0≤ t) (h : ∀ A : Desk p ε,∑ i,C i*A.loss (T i)≤ t) :
    t∈Many.bounds E 2 p 0 ε := by
  let μ := Measure.sum fun i => ENNReal.ofReal (C i) • Measure.dirac i
  refine ⟨hn,Fin n,inferInstance,μ,table T,⟨?_⟩,?_⟩
  · simp only [μ,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
      measure_univ,smul_eq_mul,mul_one,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg
        (fun i _ => hc i),hs,ENNReal.ofReal_one]
  intro F hF h₀ B m R hR b
  obtain ⟨A,hA⟩ := to_desk hF h₀ hR b T
  simp only [μ,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,tsum_fintype,
    risk,smul_eq_mul,←ENNReal.ofReal_mul (hc _),hA]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hc i) (show 0≤A.loss (T i) from A.space.nn _))]
  exact ENNReal.ofReal_le_ofReal (h A)

end PL01.Family.Coin.Noise.OracleGame
