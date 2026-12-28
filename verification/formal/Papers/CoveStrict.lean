import Papers.CoveOuter
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

variable {K : Couple N k}
theorem away (K : Couple N k) (p : Ix N) (η : ℝ) (S : Device N i) (hi : i<N)
    (h : width N k<width N i) :
    ∀ᶠ b : ℝ × ℝ in 𝓝 (0,0), ∀ Z∈globe N,0< surplus K S p η (b,Z) := by
  apply uniform (compact_globe _)
  intro Z _
  have hn := K.hn
  have hl := data_limit K.toGerm i p η Z
  have hr := data_limit K.toGerm k p η Z
  have hd : Tendsto (fun x : RunSpace N => x.1.1) (𝓝 ((0,0),Z)) (𝓝 0) := continuousAt_fst.fst
  have hc := (((cap_strict hn S).cont.tendsto.comp hl).sub
    ((cap_strict hn K.test).cont.tendsto.comp hr)).mul
    (((time_cont S hn).tendsto.comp hl).add ((time_cont K.test hn).tendsto.comp hr))
  have ht := (hc.div_const 2).sub (hd.mul (((bill_cont K.toGerm k).continuousAt.tendsto.comp hd).sub
    ((bill_cont K.toGerm i).continuousAt.tendsto.comp hd)))
  apply ht.eventually (lt_mem_nhds ?_)
  rw [zero_mul,sub_zero,time_origin S hn,time_origin K.test hn]
  exact div_pos (mul_pos (sub_pos.mpr (cap_lt hn K.hk hi K.test S h)) (by positivity)) (by norm_num)

def Works (R : Germ N k) (S : Device N i) (p : Ix N) (η : ℝ) :=
  ∀ᶠ b : ℝ × ℝ in 𝓝 (0,0), ∀ Z∈globe N, 0<b.1 →
    energyAt R i b.1≤height S (data R i p η (b,Z))

theorem center_safe (hs : Follows K p η b ε) (hb : 0≤b) (he : 0<ε) :
    Works K.toGerm K.test p η := by
  have ht := (continuousAt_fst (p:=((0,0):ℝ × ℝ))).eventually
    (eventually_nhdsWithin_iff.mp K.points)
  filter_upwards [hs,ht] with x h hc Z hZ hd
  have hp := hc hd
  have ho := h Z hZ hd
  have hm : 0≤b*units Z p := mul_nonneg hb (units_nn _ _)
  have hn : x.2^2*(-b*units Z p-ε)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hm,he])
  rw [energyAt,hp.height]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (ho.trans hn) hp.earn_pos)

theorem remote_safe (hs : Follows K p η b ε) (hb : 0≤b) (he : 0<ε)
    (hi : i<N) (h : width N k<width N i) (S : Device N i) :
    Works K.toGerm S p η := by
  filter_upwards [center_safe hs hb he,away K p η S hi h,
    data_near K.toGerm p η S,data_near K.toGerm p η K.test] with x h₀ h₁ h₂ h₃ Z hZ hd
  have e := surplus_eq K S p η (x,Z) (h₂ Z hZ hd) (h₃ Z hZ hd)
  exact sub_nonneg.mp ((add_nonneg (sub_nonneg.mpr (h₀ Z hZ hd)) (mul_pos hd (h₁ Z hZ)).le).trans e.ge)

end PL01.Family.Coin.Fixed.Core.Star
