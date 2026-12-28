import Papers.WashAtomic
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Oracle Coin.Finite
variable {j : ℕ}
def full (p : ℝ) := sSup (Set.range fun d : ℕ => sInf (allRisks (Coin.Finite.Space d) p))
def atoms (p : ℝ) (j : ℕ) := sSup (Set.range fun d : ℕ => sInf (atomRisks (Coin.Finite.Space d) p j))

lemma entry (p : ℝ) (d : ℕ) : 1 ∈ allRisks (Coin.Finite.Space d) p :=
  dirac_mix (constant (j:=1) (by decide))

lemma full_dim (p : ℝ) (d : ℕ) : sInf (allRisks (Coin.Finite.Space d) p) ≤ full p := by
  refine le_csSup ⟨1,?_⟩ (Set.mem_range_self d)
  rintro _ ⟨d,rfl⟩
  exact csInf_le ⟨0,fun _ h => h.1⟩ (entry p d)

lemma atom_dim (p : ℝ) (hj : 0<j) (d : ℕ) :
    sInf (atomRisks (Coin.Finite.Space d) p j) ≤ atoms p j := by
  refine le_csSup ⟨1,?_⟩ (Set.mem_range_self d)
  rintro _ ⟨d,rfl⟩
  exact csInf_le ⟨0,fun _ h => h.1⟩ (constant hj)

lemma unrestricted (p : ℝ) (hj : 0<j) : full p ≤ atoms p j := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  refine le_trans ?_ (atom_dim p hj d)
  exact le_csInf ⟨1,constant hj⟩ (fun _ h => csInf_le ⟨0,fun _ t => t.1⟩ (dirac_mix h))

lemma discrete (p : ℝ) (hj : 0<j) : finiteValue p j 2 ≤ atoms p j := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  refine le_trans ?_ (atom_dim p hj d)
  exact le_csInf ⟨1,constant hj⟩ (fun _ h => csInf_le (risks_bdd _) (forget h))

lemma at_most (h : ∀ d, r ∈ atomRisks (Coin.Finite.Space d) p j) : atoms p j ≤ r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  exact csInf_le ⟨0,fun _ t => t.1⟩ (h d)

end PL01.Family.Coin.Trails.Arc.Shield
