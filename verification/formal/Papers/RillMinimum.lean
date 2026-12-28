import Papers.RillDistance
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def mass (t : ℝ) := (W+1)*D.depth (bend t)-M*D.delay t
lemma mass_zero (t : ℝ) : D.depth (bend t)≤D.mass t := by
  rw [mass]
  linarith only [D.front t]

lemma min_exists : ∃ t,∀ r,D.mass t≤D.mass r := by
  have h : Continuous D.mass := by
    unfold mass delay
    exact (continuous_const.mul D.depth_cont).sub (continuous_const.mul (continuous_id.sub continuous_const))
  let L := st D.sigma/M-D.mass 0/M
  let U := st D.sigma/M+W*D.mass 0/M
  have h₁ (r : ℝ) (hr : D.mass r≤D.mass 0) : r∈Icc L U := by
    have hx := D.front r
    have hn := D.depth_nn r
    have hs := (D.mass_zero r).trans hr
    have he : -M*D.delay r ≤ D.mass 0 := by
      rw [mass] at hr
      linarith only [hr,mul_nonneg wp.le hn,hn]
    have hf := hx.trans (mul_le_mul_of_nonneg_left hs wp.le)
    rw [delay] at he hf
    constructor
    · unfold L
      rw [sub_le_comm,le_div_iff₀ mp]
      linarith only [he]
    unfold U
    rw [←sub_le_iff_le_add',le_div_iff₀ mp]
    linarith only [hf]
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn ⟨0,h₁ 0 le_rfl⟩ h.continuousOn
  refine ⟨t,fun r => ?_⟩
  rcases le_total (D.mass r) (D.mass 0) with he|he
  · exact ht (h₁ r he)
  exact (ht (h₁ 0 le_rfl)).trans he

def best := D.min_exists.choose
def dist := D.mass D.best
lemma best_le (t : ℝ) : D.dist≤D.mass t := D.min_exists.choose_spec t
lemma nonneg : 0≤D.dist := (D.depth_nn _).trans (D.mass_zero _)

lemma full_range (hx : 0<x) : ∃ t,D.depth (bend t)=x := by
  let b := (D.pressure 0+1)/x
  let u := max (-b) (st D.sigma/M+W*x/M)
  have ht : -b≤u := le_max_left _ _
  have h₁ : D.depth (bend (-b))≤x := by
    have hb : 0<b := div_pos (by linarith only [D.pressure_nn 0]) hx
    have he : b*x=D.pressure 0+1 := div_mul_cancel₀ _ hx.ne'
    apply le_of_mul_le_mul_left _ hb
    linarith only [he,D.supports (-b) 0,D.pressure_nn (-b)]
  have h₂ : x≤D.depth (bend u) := by
    have he : st D.sigma/M+W*x/M≤u := le_max_right _ _
    rw [←le_sub_iff_add_le',div_le_iff₀ mp] at he
    apply le_of_mul_le_mul_left _ wp
    exact le_trans (by rw [delay];linarith only [he]) (D.front _)
  obtain ⟨t,_,h⟩ := intermediate_value_Icc ht D.depth_cont.continuousOn ⟨h₁,h₂⟩
  exact ⟨t,h⟩
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
