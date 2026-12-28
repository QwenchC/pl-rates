import Papers.FleetPrice
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

def spec (K : Couple N (N/2)) (η δ : ℝ) (Z : Mat N) : Laboratory N :=
  (δ,panel (N/2) (trial (K.block δ) η Z) (build (K.block δ) η Z))
def cutoff (N : ℕ) := √2*widthB N (N/2)+1

lemma cap_event (K : Couple N (N/2)) (η : ℝ) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),triangular x.2 → 0<x.1 →
      Usable K.test x.1 (spec K η x.1 x.2).2 ∧ cap K.test (spec K η x.1 x.2)<cutoff N := by
  apply normalize_event (P:=fun δ Z => Usable K.test δ (spec K η δ Z).2 ∧
    cap K.test (spec K η δ Z)<cutoff N) K.hn
  have hu : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,
      cap K.test (data K.toGerm (N/2) (mid N) η (x,Z))<cutoff N := by
    apply uniform (compact_globe _)
    intro Z _
    have ht := (cap_strict K.hn K.test).cont.tendsto.comp (data_limit K.toGerm (N/2) (mid N) η Z)
    exact ht.eventually (gt_mem_nhds (by rw [device_zero K.hn K.hk,cutoff];linarith))
  filter_upwards [hu,data_near K.toGerm (mid N) η K.test] with x h hs Z hZ hd
  simp only [spec,trial_scale,build_scale]
  exact ⟨hs Z hZ hd,h Z hZ⟩

lemma separation_event (hf : Follows K (mid N) η b ε) (hb : 0≤b) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),triangular x.2 → 0<x.1 →
      ‖x.2‖^2*ε≤earn (K.block x.1)*
        (height K.test (spec K η x.1 x.2)-(K.row x.1).t^2/2) := by
  apply normalize_event (P:=fun δ Z => ‖Z‖^2*ε≤earn (K.block δ)*
    (height K.test (spec K η δ Z)-(K.row δ).t^2/2)) K.hn
  filter_upwards [hf] with x h Z hZ hd
  have he := h Z hZ hd
  rw [norm_smul,hZ.2,mul_one,Real.norm_eq_abs,sq_abs,spec,trial_scale,build_scale]
  change x.2^2*ε ≤ earn (K.block x.1)*
    (height K.test (x.1,perturbed K.toGerm (mid N) η (x,Z))-(K.row x.1).t^2/2)
  linarith only [he,mul_nonneg (sq_nonneg x.2) (mul_nonneg hb (units_nn Z (mid N)))]

lemma strict_bound (K : Couple N (N/2)) (hr : 0<r) (he : 0<ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ),earn (K.block δ)*
      ((√2+δ*cutoff N)^2/2-(K.row δ).t^2/2)<r^2*ε := by
  have h : ContinuousAt (fun δ => earn (K.block δ)*
      ((√2+δ*cutoff N)^2/2-(K.row δ).t^2/2)) 0 := by
    have ha := (earn_cda K.analytic).continuousAt
    have ht := K.varies.t.continuousAt
    fun_prop
  have hp := mul_pos (sq_pos_of_pos hr) he
  exact h.eventually (gt_mem_nhds (by simpa [K.time0] using hp))

end PL01.Family.Coin.Fixed.Core.Star
