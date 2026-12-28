import Papers.StepCost
import Papers.FixedResistance
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

abbrev detValue (p : ℝ) (N : ℕ) := Coin.Finite.finiteValue p 1 N

lemma dominates (hn : 0<N) (hd : 0<δ) (he : p=δ^2/(1+δ^2))
    (hr : r∈values p N 1) : detValue p N ≤ r := by
  have h₁ : 0≤r := by
    obtain ⟨A,c,hc,_,h⟩ := hr
    obtain ⟨F,hF,h0,_⟩ := resistance hn hd he (E:=Coin.Finite.Space (N+1)) (by simp [Coin.Finite.Space])
    apply le_trans _ (h _ _ hF h0)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hF.2.2.1 (mem_range_self _))
  obtain ⟨A,c,hc,hq,h⟩ := hr
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  apply csInf_le (Coin.Finite.risks_bdd _)
  refine ⟨h₁,fun i => strategy (A i),c,hc,hq,?_⟩
  intro F hF h0
  simp only [execution]
  exact h _ F hF h0

lemma sandwich (hn : 2≤N) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ p, p=δ^2/(1+δ^2) →
      expansion N (N/2) δ-C*δ^4 ≤ detValue p N ∧ detValue p N ≤ Wm p N 1 ∧
      Wm p N 1 ≤ expansion N (N/2) δ+C*δ^4 := by
  let R := constants hn
  obtain ⟨c,f,hc,_,h⟩ := tables.{0} hn (middle hn)
  refine ⟨max c (err R),hc.trans_le (le_max_left _ _),?_⟩
  filter_upwards [R.local_scale,h] with δ d hf
  rintro _ rfl
  have hr : expansion N (N/2) δ+c*δ^4 ∈ values (δ^2/(1+δ^2)) N 1 := by
    refine ⟨fun _ => absolute (f δ),fun _ => 1,fun _ => zero_le_one,by simp,?_⟩
    intro E _ _ _ F hF h0
    rw [Fin.sum_univ_one,one_mul]
    exact hf _ _ hF h0
  have hu := fun s hs => dominates (N:=N) (r:=s) (by omega) d.pos rfl hs
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg d.pos.le 4)) _).trans (d.approx.trans d.lower),
    le_csInf ⟨_,hr⟩ hu,(csInf_le ⟨_,hu⟩ hr).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg d.pos.le 4)) _)⟩

end PL01.Family.Coin.Fixed.Core.Steps
