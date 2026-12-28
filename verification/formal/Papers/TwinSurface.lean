import Papers.TwinEnergy
import Papers.TwinGradient
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

lemma strict_correction (hn : 2≤N) (R : Device N k) :
    Strict (correction R) (atZero N k) := by
  have hp : 0<N := by omega
  have hs : ContDiffAt ℝ ω (fun x : Laboratory N => Saddle.speed x.2.1) (atZero N k) :=
    speed_cda (x₀:=atZero N k) (Q:=fun x => x.2.1) (by fun_prop)
      (regular_diag (share_pos hp) _) (diag_mass (share_pos hp))
  have hl : ContDiffAt ℝ ω (fun x : Laboratory N => x.1) (atZero N k) := by fun_prop
  have he := (cap_strict hn R).choose_spec
  have hc := (hl.hasStrictFDerivAt (by simp)).mul (he.mul he)
  have hd := ((hs.hasStrictFDerivAt (by simp)).mul he).add
    (hc.mul (hasStrictFDerivAt_const (𝕜:=ℝ) (c:=(1/2:ℝ)) (x:=atZero N k)))
  refine ⟨_,hd.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)⟩
  simp only [correction,Pi.mul_apply,Pi.add_apply]
  ring

lemma Clean.plus (hx : Clean k X) (hy : Clean k Y) (t : ℝ) : Clean k (X+t • Y) := by
  constructor
  · intro i j
    simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,hx.1 i j,hy.1 i j]
  funext i
  by_cases h : i∈free N k
  · exact ite_eq_left h
  have he := congrFun hx.2 i
  have hf := congrFun hy.2 i
  rw [pin,ite_eq_right h] at he hf
  simp only [pin,ite_eq_right h,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    ←he,←hf,smul_zero,zero_add]

lemma local_hold (hn : 2≤N) (R : Device N k) :
    ∀ᶠ u in 𝓝 (atZero N k),0<u.1 → Clean k u.2 → ∀ Y : Panel N,Clean k Y →
      ∀ᶠ t : ℝ in 𝓝 0, baseEnergy (u.2+t • Y)-baseEnergy u.2+
      u.1*(correction R (u.1,u.2+t • Y)-correction R u)≤ t*quoteAt R u Y := by
  filter_upwards [eventually_eventually_nhds.mpr (small hn R),small hn R] with x h g hd hc Y hy
  have ht : Tendsto (fun t : ℝ => (x.1,x.2+t • Y)) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => (x.1,x.2+t • Y)) by fun_prop).tendsto 0
  filter_upwards [ht.eventually h] with t e
  have h₁ := g hd hc
  have h₂ := e hd (hc.plus hy t)
  have hh := h₁.delta h₂
  rw [values_split h₁,values_split h₂,add_sub_cancel_left,map_smul,smul_eq_mul] at hh
  rw [mul_sub]
  linarith only [hh]

end PL01.Family.Coin.Fixed.Core.Star
