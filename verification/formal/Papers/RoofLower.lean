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



lemma fee_small (hν : 0<ν) (ha : 0<a) (m : ℕ) :
    ∃ d : ℕ, (m:ℝ≥0∞)*allowance ν d ≤ ENNReal.ofReal a := by
  obtain ⟨d,hd⟩ := exists_nat_gt (m*(18/ν^2)/a)
  refine ⟨d,?_⟩
  rw [allowance,←ENNReal.ofReal_natCast,←mul_assoc,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←div_eq_mul_one_div]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity),←div_le_iff₀' ha]
  linarith only [hd]

lemma one_risk (N : ℕ) (p : ℝ) (d : ℕ) : 1 ∈ risks (Coin.Finite.Space d) p N := by
  refine ⟨zero_le_one,Unit,inferInstance,Measure.dirac (),fun _ _ => 0,inferInstance,
    fun _ _ => measurable_const,?_⟩
  intro F _ hF
  simp [query,hF]

lemma at_dimension (p : ℝ) (N d : ℕ) : sInf (risks (Coin.Finite.Space d) p N) ≤ random p N := by
  refine le_csSup ⟨1,?_⟩ (Set.mem_range_self d)
  rintro _ ⟨j,rfl⟩
  exact csInf_le ⟨0,fun _ h => h.1⟩ (one_risk _ _ j)

lemma nonneg (p : ℝ) (N : ℕ) : 0 ≤ random p N :=
  (le_csInf ⟨1,one_risk N p 1⟩ (fun _ h => h.1)).trans (at_dimension p N 1)

theorem lower (hε : 0 < ε) (n : ℕ) :
    product (wide ε n) (narrow ε n) n ≤ random (1/(1+ε)) (n+1) := by
  by_contra! h
  obtain ⟨r,hr,hl⟩ := exists_between h
  obtain ⟨ν,hν,hh⟩ := universal hε ((nonneg _ _).trans_lt hr) hl
  obtain ⟨a,ha,hb⟩ := exists_between hr
  obtain ⟨d,hd⟩ := fee_small hν (sub_pos.mpr hb) (count (n+1+1))
  let D := n+1+d+2
  have hv := hh (Coin.Finite.Space D) d (by simp [Coin.Finite.Space,D])
  apply (not_le_of_gt ha)
  apply le_trans _ (at_dimension _ _ D)
  apply le_csInf ⟨1,one_risk _ _ D⟩
  intro t ht
  have hs := ht.1
  have hz := (hv.lower ht).trans (add_le_add le_rfl hd)
  rw [←ENNReal.ofReal_add hs (sub_nonneg.mpr hb.le),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hs (sub_nonneg.mpr hb.le))] at hz
  linarith only [hz]

end PL01.Family.Oracle.Ill.Roof
