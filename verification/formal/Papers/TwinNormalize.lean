import Papers.TwinApproach
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

abbrev Zoom (N : ℕ) := ℝ × RunSpace N
def shrink (x : Zoom N) : RunSpace N := (x.1 • x.2.1,x.2.2)
def valid (N : ℕ) := {x : Zoom N | 0<x.1 ∧ 0<(shrink x).1.1}
def directions (N : ℕ) := sphere (0 : ℝ × ℝ) 1 ×ˢ globe N

lemma zoom (u : ℝ × ℝ) (Z : Mat N) :
    Approach (𝓝[valid N] (0,u,Z)) shrink Prod.fst Z u.1 u.2 := by
  have hc : Continuous (shrink (N:=N)) := by unfold shrink;fun_prop
  have h₁ : Tendsto (fun x : Zoom N => x.2.1.1) (𝓝[valid N] (0,u,Z)) (𝓝 u.1) :=
    continuousAt_snd.fst.fst.continuousWithinAt.tendsto
  have h₂ : Tendsto (fun x : Zoom N => x.2.1.2) (𝓝[valid N] (0,u,Z)) (𝓝 u.2) :=
    continuousAt_snd.fst.snd.continuousWithinAt.tendsto
  constructor
  · have e := (hc.continuousWithinAt (s:=valid N) (x:=(0,u,Z))).tendsto
    rw [show shrink (0,u,Z)=((0,0),Z) by simp [shrink];rfl] at e
    exact e
  · exact continuousAt_fst.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with _ h;exact h.1.ne'
  · filter_upwards [self_mem_nhdsWithin] with _ h;exact h.2
  · apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with x h
    change x.2.1.1=x.1*x.2.1.1/x.1
    exact (mul_div_cancel_left₀ _ h.1.ne').symm
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with x h
  change x.2.1.2=x.1*x.2.1.2/x.1
  exact (mul_div_cancel_left₀ _ h.1.ne').symm

lemma unzoom {P : RunSpace N → Prop}
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x∈directions N,(t,x)∈valid N → P (shrink (t,x))) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,0<u.1 → P (u,Z) := by
  have ht : Tendsto (fun u : ℝ × ℝ => ‖u‖) (𝓝 (0,0)) (𝓝 0) := by
    have e := (continuous_norm (E:=ℝ × ℝ)).tendsto 0
    rw [norm_zero] at e
    exact e
  filter_upwards [ht.eventually h] with u hu Z hZ h₁
  have hp : 0<‖u‖ := norm_pos_iff.mpr (fun e => h₁.ne' (congrArg Prod.fst e))
  let v := ‖u‖⁻¹ • u
  have he : shrink (‖u‖,v,Z)=(u,Z) := Prod.ext (smul_inv_smul₀ hp.ne' _) rfl
  have hv : (v,Z)∈directions N := by
    refine ⟨?_,hZ⟩
    rw [Metric.mem_sphere,dist_zero_right]
    rw [show v=‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hh : (‖u‖,v,Z)∈valid N := ⟨hp,by rw [he];exact h₁⟩
  simpa only [he] using hu (v,Z) hv hh

end PL01.Family.Coin.Fixed.Core.Star
