import Papers.StepVariable
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

open Asymptotics

def leading (N : ℕ) (p : ℝ) :=
  1-2*weight N^2*p+4*weight N^2*widthB N (N/2)*p^(3/2:ℝ)

lemma sharp_pair (hn : 2≤N) :
    ∃ c : ℝ, ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ x ∈ Icc (detValue p N) (Wm p N 1),
      |x-leading N p|≤c*p^2 := by
  obtain ⟨d,hd,h⟩ := sandwich hn
  refine ⟨4*d+4*weight N^2+4*weight N^2*widthB N (N/2),?_⟩
  filter_upwards [scale_event h,self_mem_nhdsWithin] with p hs hp
  obtain ⟨δ,hw,hδ,hu,he,hv,hl,hb⟩ := hs
  obtain ⟨h1,_,h2⟩ := hw p he
  have hp' := mem_Ioi.mp hp
  obtain ⟨h3,h4⟩ := cube_p hp' hδ hu hl hb
  have hh : d*δ^4≤4*d*p^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg δ) hv 2) hd.le]
  have hb' := bpos hn (N/2)
  have ha := sq_nonneg (weight N)
  have ht := mul_nonneg ha hb'.le
  intro x hx
  unfold expansion at h1 h2
  rw [leading,abs_le]
  constructor
  · linarith only [hx.1,h1,hh,mul_le_mul_of_nonneg_left hb ha,mul_nonneg ht h3,
      mul_nonneg ht (sq_nonneg p)]
  linarith only [hx.2,h2,hh,mul_nonneg ha hl,mul_le_mul_of_nonneg_left h4 ht,
    mul_nonneg ha (sq_nonneg p)]

theorem deterministic (hn : 2≤N) :
    (fun p => detValue p N-leading N p) =O[𝓝[>] (0:ℝ)] (fun p : ℝ => p^2) ∧
    (fun p => Wm p N 1-leading N p) =O[𝓝[>] (0:ℝ)] (fun p : ℝ => p^2) := by
  obtain ⟨d,_,h⟩ := sandwich hn
  obtain ⟨c,hc⟩ := sharp_pair hn
  constructor <;> apply isBigO_iff.mpr <;> refine ⟨c,?_⟩ <;>
    filter_upwards [scale_event h,hc] with p hs hp <;>
    obtain ⟨δ,hw,_,_,he,_⟩ := hs <;>
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p)]
  · exact hp _ ⟨le_rfl,(hw p he).2.1⟩
  exact hp _ ⟨(hw p he).2.1,le_rfl⟩

end PL01.Family.Coin.Fixed.Core.Steps
