import Papers.Visible
import Papers.FairCoin
/-! Paper III. A two-point rank test on the first arc and the two alternatives
for the remaining direction. Only the support in neighbourhoods is used. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {V x B C r s w z : ℝ}

def unit1 : Triple := ![0,1,0]
def direct (B C : ℝ) : Triple := ![0,1/B,1/C]
def trace (T : Law a) (V : ℝ) (v : Triple) : Prop :=
  ∃ t : ℝ, Ioo V 1 ∩ (T.law 1).μ.support ∈ 𝓝 t ∧ HasDerivAt T.ψ v t

lemma in_span {v : Triple} (h : trace T V v) : v ∈ visible P T d V := by
  obtain ⟨t,hh,ht⟩ := h
  have he : ∀ᶠ z in 𝓝 t,T.ψ z ∈ visible P T d V := by
    filter_upwards [hh] with z hz
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (mem_image_of_mem _ hz))
  apply (visible P T d V).closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp ht)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hz he.self_of_nhds)

lemma rank_two {A H : Triple} (h : r*z ≠ s*w)
    (hu : trace T V (r • A + s • H)) (hv : trace T V (w • A + z • H)) :
    H ∈ visible P T d V := by
  let W := visible P T d V
  have h₁ : (r*z-s*w) • H ∈ W := by
    rw [show (r*z-s*w) • H = r • (w • A+z • H)-w • (r • A+s • H) by module]
    exact W.sub_mem (W.smul_mem _ (in_span hv)) (W.smul_mem _ (in_span hu))
  simpa [inv_smul_smul₀ (sub_ne_zero.mpr h)] using W.smul_mem (r*z-s*w)⁻¹ h₁

theorem arc_pair (hd : 0<d) (hc : 0 ≤ x/B)
    (h : r*z ≠ s*w)
    (hu : trace T V (r • direct B C + s • (unit0-(x/B) • unit1)))
    (hv : trace T V (w • direct B C + z • (unit0-(x/B) • unit1)))
    (hk : (∃ k : ℝ, k≠0 ∧ trace T V (k • unit1)) ∨ 0<atom P 1 1) :
    unit0 ∈ visible P T d V := by
  let W := visible P T d V
  have hh : unit0-(x/B) • unit1 ∈ W := rank_two h hu hv
  rcases hk with ⟨k,hk,hm⟩|ha
  · have hi : k • unit1 ∈ W := in_span hm
    have he : unit1 ∈ W := by simpa [inv_smul_smul₀ hk] using W.smul_mem k⁻¹ hi
    simpa using W.add_mem hh (W.smul_mem (x/B) he)
  have hj : vertex P d ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have he : vertex P d = atom P 1 1 • (d • unit0 + unit1) := by
    ext i
    fin_cases i <;> simp [unit0,unit1,vertex]
  rw [he] at hj
  have hh' : d • unit0 + unit1 ∈ W := by
    simpa [inv_smul_smul₀ ha.ne'] using W.smul_mem (atom P 1 1)⁻¹ hj
  have h₀ : (1+d*(x/B)) • unit0 ∈ W := by
    rw [show (1+d*(x/B)) • unit0 =
      (unit0-(x/B) • unit1)+(x/B) • (d • unit0+unit1) by module]
    exact W.add_mem hh (W.smul_mem _ hh')
  have hz : 0<1+d*(x/B) := by positivity
  simpa [inv_smul_smul₀ hz.ne'] using W.smul_mem (1+d*(x/B))⁻¹ h₀

end Coin
end TwoQuery.Dual
end PL01.Family
