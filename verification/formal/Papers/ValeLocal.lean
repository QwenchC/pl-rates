import Papers.ValeLarge
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

lemma cont_axis : Continuous (fun z => H (max z 0)) :=
  continuous_H.comp_continuous (by fun_prop) (fun _ => mem_Ici.mpr (le_max_right _ _))

lemma budget (hc : 0≤c) (hy : y<H c) :
    ∀ᶠ b in 𝓝 c,∃ d>0,∀ᶠ η in 𝓝[>] (0:ℝ),∀ z,
      0≤z → |z-b|<d → y*η^2≤K-game η (z*η^2) := by
  rcases hc.eq_or_lt with h|h
  · rw [←h,h_zero] at hy
    exact Eventually.of_forall (fun _ => ⟨1,zero_lt_one,(negligible hy).mono fun _ he _ hz _ =>
      he _ (mul_nonneg hz (sq_nonneg _))⟩)
  have he : ∀ᶠ z in 𝓝[<] c,y<H (max z 0) :=
    (cont_axis.continuousAt.eventually (lt_mem_nhds
      (by rwa [max_eq_left hc] : y<H (max c 0)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,h₁,h₂⟩ := (he.and (Ioo_mem_nhdsLT h)).exists
  rw [max_eq_left h₁.le] at hx
  obtain ⟨a,ha,hb⟩ := exists_between h₂
  filter_upwards [lt_mem_nhds hb] with b hb
  refine ⟨b-a,sub_pos.mpr hb,?_⟩
  filter_upwards [Deck.finite_gain h₁.le (sub_pos.mpr ha) hx,self_mem_nhdsWithin]
    with η ht he z _ hz
  apply ht
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos (mem_Ioi.mp he))
  linarith only [(abs_lt.mp hz).1]

lemma pointwise (hc : 0≤c) (hq : 0<q) :
    ∀ᶠ z in 𝓝 ((0:ℝ),c),0<z.1 → 0≤z.2 →
      z.1^2*H z.2-q*(z.1^2+z.2*z.1^2) ≤ K-game z.1 (z.2*z.1^2) := by
  let y := H c-q/2
  have hy : y<H c := sub_lt_self _ (by positivity)
  obtain ⟨d,hd,hs⟩ := (budget hc hy).self_of_nhds
  obtain ⟨t,ht,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hh : H (max c 0)<y+q := by rw [max_eq_left hc];unfold y;linarith
  have he := cont_axis.continuousAt.eventually (gt_mem_nhds hh)
  have h₁ := continuous_snd.continuousAt (x:=((0:ℝ),c)) |>.tendsto
  have h₂ := continuous_fst.continuousAt (x:=((0:ℝ),c)) |>.tendsto
  filter_upwards [h₁.eventually he,h₁.eventually (Metric.ball_mem_nhds c hd),
    h₂.eventually (gt_mem_nhds (mem_Ioi.mp ht))] with z hz hu ht' hp hr
  rw [Real.dist_eq] at hu
  rw [max_eq_left hr] at hz
  have hb := hv (show z.1∈Ioo (0:ℝ) t from ⟨hp,ht'⟩) z.2 hr hu
  linarith only [hb,mul_le_mul_of_nonneg_right (le_of_lt hz) (sq_nonneg z.1),
    mul_nonneg hq.le (mul_nonneg hr (sq_nonneg z.1))]

theorem bounded (d : ℝ) (hq : 0<q) :
    ∀ᶠ η in 𝓝[>] (0:ℝ),∀ ε∈Icc (0:ℝ) (d*η^2),
      Micro.test η ε-q*(η^2+ε)≤K-game η ε := by
  have h := Fixed.Core.Star.uniform (x:=(0:ℝ)) (J:=Icc (0:ℝ) d)
    (P:=fun s z => 0< s → 0≤z → s^2*H z-q*(s^2+z*s^2) ≤ K-game s (z*s^2))
    isCompact_Icc (fun _ hz => pointwise hz.1 hq)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with η he hp ε hε
  have ht := sq_pos_of_pos (mem_Ioi.mp hp)
  have hn : ε/η^2∈Icc (0:ℝ) d := ⟨div_nonneg hε.1 ht.le,(div_le_iff₀ ht).mpr hε.2⟩
  have hh := he _ hn hp hn.1
  rwa [div_mul_cancel₀ _ ht.ne'] at hh

end PL01.Family.Coin.Noise.OracleGame
