import Papers.RoofTables
import Papers.RoofOrder
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Fixed
variable {δ : ℝ} {N m : ℕ}

open Asymptotics
lemma parameter (hp : 0<p) (hu : p≤1/17) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ p=δ^2/(1+δ^2) ∧ δ^2 ≤ 2*p ∧
      0 ≤ δ^2-p ∧ δ^2-p ≤ 2*p^2 := by
  have ht : 0 < 1-p := by linarith
  let δ := √(p/(1-p))
  have he : δ^2=p/(1-p) := Real.sq_sqrt (by positivity)
  have hd : 0 < δ := by unfold δ;positivity
  have hh : δ^2 ≤ 2*p := by rw [he,div_le_iff₀ ht];nlinarith
  refine ⟨δ,hd,?_,?_,hh,?_,?_⟩
  · have h : δ^2 ≤ 1/16 := by rw [he,div_le_iff₀ ht];linarith
    nlinarith only [h]
  · rw [he];field_simp;ring
  · linarith only [(eq_div_iff ht.ne').mp he,mul_pos hp (sq_pos_of_pos hd)]
  linarith only [(eq_div_iff ht.ne').mp he,mul_le_mul_of_nonneg_left hh hp.le]

theorem sharp (hn : 2≤N) (hp : 0<p) (hu : p≤1/17) :
    |random p N-(1-2*Coin.Fixed.weight N^2*p)| ≤
      (4*Coin.Fixed.weight N^2+4*meshError N)*p^(exponent N) := by
  obtain ⟨δ,hd,hδ,he,hv,hl,hb⟩ := parameter hp hu
  obtain ⟨k,hg⟩ := refine_grid hd hδ
  obtain ⟨hw,ht,ht'⟩ := lots hn hd hδ he hg
  obtain ⟨h1,h2⟩ := power_compare hn hp (by linarith) hd hv
  have hm := mesh_nn N
  have hr := ht.trans ht'
  unfold bottom at hw
  unfold top at hr
  rw [abs_le]
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_left hb (sq_nonneg (Coin.Fixed.weight N)),
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (Coin.Fixed.weight N)),
      show 0 ≤ meshError N*p^(exponent N) by positivity]
  linarith only [hr,mul_le_mul_of_nonneg_left h2 hm,
    mul_nonneg (sq_nonneg (Coin.Fixed.weight N)) hl,show 0≤Coin.Fixed.weight N^2*p^(exponent N) by positivity]

theorem main_rate (hn : 2≤N) :
    (fun p => random p N-(1-2*Coin.Fixed.weight N^2*p)) =O[𝓝[>] (0:ℝ)]
      (fun p : ℝ => p^(3/2+chi N/8:ℝ)) := by
  apply isBigO_iff.mpr
  refine ⟨4*Coin.Fixed.weight N^2+4*meshError N,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/17 by norm_num)] with p hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp.1.le _)]
  exact sharp hn hp.1 hp.2.le

end PL01.Family.Oracle.Ill.Roof
