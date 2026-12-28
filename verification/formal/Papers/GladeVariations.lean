import Papers.GladeMix
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Solves
variable (A : Solves f v w t x ρ)
include A

lemma first (hq : Prob q) (hb : OracleGame.Ladder.avg q w≤x) :
    OracleGame.Ladder.avg ρ (linear f v t ρ)≤OracleGame.Ladder.avg q (linear f v t ρ) := by
  apply sub_nonneg.mp
  apply Deck.test_quad (y:=t*(OracleGame.Ladder.avg q v-OracleGame.Ladder.avg ρ v)^2/2)
  intro u hu
  have he : OracleGame.Ladder.avg (pair u ρ q) w≤x := by
    rw [avg_mix]
    linarith only [mul_le_mul_of_nonneg_left hb hu.1.le,
      mul_le_mul_of_nonneg_left A.bound (sub_nonneg.mpr hu.2)]
  have hm := A.least _ (mix_ok A.prob hq ⟨hu.1.le,hu.2⟩) he
  rw [cost,cost,avg_mix,avg_mix] at hm
  unfold linear
  rw [avg_add,avg_scale,avg_add,avg_scale]
  linear_combination hm
end Solves

structure Stationary (w g : ι → ℝ) (x : ℝ) (ρ : ι → ℝ) : Prop where
  prob : Prob ρ
  bound : OracleGame.Ladder.avg ρ w≤x
  least : ∀ q,Prob q → OracleGame.Ladder.avg q w≤x → OracleGame.Ladder.avg ρ g≤OracleGame.Ladder.avg q g

namespace Stationary
variable (A : Stationary w g x ρ)
include A

lemma inactive (h : OracleGame.Ladder.avg ρ w<x) (i : ι) : OracleGame.Ladder.avg ρ g≤g i := by
  have hc : ContinuousAt (fun t : ℝ => (1-t)*OracleGame.Ladder.avg ρ w+t*w i) 0 := by fun_prop
  have he := hc.eventually (gt_mem_nhds (by simpa using h : (1-0)*OracleGame.Ladder.avg ρ w+0*w i<x))
  obtain ⟨t,hv,ht⟩ := ((he.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hh := A.least _ (mix_ok A.prob (pure_ok i) ⟨ht.1.le,ht.2.le⟩)
    (by rw [avg_mix,avg_pure];exact hv.le)
  rw [avg_mix,avg_pure] at hh
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hh]

lemma single {i : ι} (hi : w i≤x) : OracleGame.Ladder.avg ρ g≤g i := by
  simpa using A.least _ (pure_ok i) (by simpa using hi)

lemma combine {i j : ι} (hi : w i<x) (hj : x<w j) :
    (w j-w i)*OracleGame.Ladder.avg ρ g≤(w j-x)*g i+(x-w i)*g j := by
  have hm := sub_pos.mpr (hi.trans hj)
  let u := (x-w i)/(w j-w i)
  have hu : u∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hi.le) hm.le,(div_le_one hm).mpr (by linarith)⟩
  have hw : OracleGame.Ladder.avg (pair u (pure i) (pure j)) w≤x := by
    rw [avg_mix,avg_pure,avg_pure]
    exact le_of_eq (by unfold u;field_simp;ring)
  have hh := A.least _ (mix_ok (pure_ok _) (pure_ok _) hu) hw
  rw [avg_mix,avg_pure,avg_pure] at hh
  unfold u at hh
  field_simp at hh
  linarith only [hh]
end Stationary

end PL01.Family.Coin.Noise.Compute
