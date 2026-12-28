import Papers.BatchLower
import Family.RRobust
/-! Paper VI. Finite support, adaptive queries within each branch, normalized at the origin.
The distribution and all policies are specified before the fixed objective is chosen. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin.Finite
open Module Oracle Oracle.Ill.Batch Scheme
variable {p a s : ℝ} {d j n : ℕ}


abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def risks (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p : ℝ) (j n : ℕ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ (M : Fin j → Alg E) (c : Fin j → ℝ), (∀ i, 0 ≤ c i) ∧ ∑ i,c i=1 ∧
    ∀ F : Smooth E, ConvexPL p F → F.f 0=1 →
      ∑ i,c i*F.f (query F (M i) n) ≤ R}

def dimensional (p : ℝ) (j n d : ℕ) := sInf (risks (Space d) p j n)
def finiteValue (p : ℝ) (j n : ℕ) := sSup (Set.range (dimensional p j n))

lemma risks_bdd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    BddBelow (risks E p j n) := ⟨0,fun _ h => h.1⟩

lemma risks_one (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hj : 0<j) : 1 ∈ risks E p j n := by
  let i : Fin j := ⟨0,hj⟩
  refine ⟨zero_le_one,fun _ _ => 0,fun l => if i=l then 1 else 0,
    fun l => by dsimp; split <;> norm_num,by simp,?_⟩
  intro F _ hF
  simp [query,hF]

lemma range_bdd (hj : 0<j) : BddAbove (Set.range (dimensional p j n)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨d,rfl⟩
  exact csInf_le (risks_bdd _) (risks_one _ hj)

lemma at_dim (p : ℝ) (hj : 0<j) (n d : ℕ) : dimensional p j n d ≤ finiteValue p j n :=
  le_csSup (range_bdd hj) (Set.mem_range_self d)

theorem fixed_seeds (hp : 0<p) (ht : p<1) (hj : 0<j) (n : ℕ) :
    floorRate p n ≤ finiteValue p j (n+1) := by
  let d := (j+1)*(n+2)
  apply le_trans _ (at_dim p hj (n+1) d)
  apply le_csInf ⟨1,risks_one _ hj⟩
  rintro _ ⟨_,M,c,hc,he,h⟩
  obtain ⟨F,hF,h0,_,hl⟩ := finite_expectation hp ht M (n:=n) (by simp [Space,d])
  exact (hl c hc he).trans (h F hF h0)

def baseline (a s : ℝ) := 1-(6+8*a)*(1-s^3)*s^6
def strategy (a s : ℝ) := scheme a (s^2)
def top (a s : ℝ) := 1-(strategy a s).gain a (s^2)*s^6

lemma det_witness [FiniteDimensional ℝ E] (h : Range p a s) (M : Alg E)
    (hd : finrank ℝ (Submodule.span ℝ {M []})+5 ≤ finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧ baseline a s ≤ F.f (query F M 2) := by
  obtain ⟨F,hF,hn,he⟩ := unit_lower M h.tiny hd
  rw [←pow_mul,show 3*2=(6:ℕ) from rfl] at hF he
  refine ⟨F,h.convex.mpr hF,hn,?_⟩
  unfold baseline
  unfold loss width mid at he
  linarith only [he]

theorem deterministic (h : Range p a s) : baseline a s ≤ finiteValue p 1 2 := by
  apply le_trans _ (at_dim p (by decide : 0<1) 2 6)
  apply le_csInf ⟨1,risks_one _ (by decide)⟩
  rintro _ ⟨_,M,c,_,he,hb⟩
  obtain ⟨F,hF,h0,hl⟩ := det_witness h (M 0) (by
    have hd := one_dim (M 0 [])
    rw [show finrank ℝ (Space 6)=6 by simp [Space]]
    omega)
  have hv := hb F hF h0
  rw [Fin.sum_univ_one] at he hv
  rw [he,one_mul] at hv
  exact hl.trans hv

lemma nonneg_top (h : Range p a s) : 0 ≤ top a s := by
  unfold top strategy
  linarith only [mul_le_mul_of_nonneg_right h.short.gain.2 (pow_nonneg h.lo.le 6),
    pow_le_pow_left₀ h.lo.le h.hi 6]

lemma two_rule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (h : Range p a s) : top a s ∈ risks E p 2 2 := by
  refine ⟨nonneg_top h,![branch (strategy a s) false,branch (strategy a s) true],
    ![3/4,1/4],fun i => by fin_cases i <;> norm_num,by norm_num [Fin.sum_univ_two],?_⟩
  intro F hF h0
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have ht := h.upper hF h0
  unfold expected at ht
  unfold top strategy
  linarith only [ht]

theorem two_upper (h : Range p a s) : finiteValue p 2 2 ≤ top a s := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  exact csInf_le (risks_bdd _) (two_rule _ h)

lemma gap (h : Range p a s) : top a s + 3*p*√p ≤ baseline a s ∧
    top a s + s^9 + 2*p*√p ≤ baseline a s := by
  have hh := mul_le_mul_of_nonneg_right h.margin (pow_nonneg h.lo.le 6)
  unfold loss width mid at hh
  unfold top strategy baseline
  constructor <;> linarith only [hh,h.compare]

theorem separated (hp : 0<p) (ht : p≤1/1000001) :
    finiteValue p 2 2 + 3*p*√p ≤ finiteValue p 1 2 := by
  obtain ⟨s,h⟩ := get_range hp ht
  exact (add_le_add_left (two_upper h) _).trans ((gap h).1.trans (deterministic h))

end Coin.Finite
end PL01.Family
