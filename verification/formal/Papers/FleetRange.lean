import Papers.FleetPlan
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

lemma exists_unit (hn : 2≤N) : (globe N).Nonempty := by
  let i : Ix N := ⟨1,by omega⟩
  let W := bump i 0
  have hi : i.val=1 := rfl
  have h : triangular W := by
    intro a b e
    have ha : a=i := by by_contra h;exact e (by simp [W,bump,h])
    have hb : b=0 := by by_contra h;exact e (by simp [W,bump,h])
    subst a b
    exact ⟨by change 0< i.val;omega,by omega⟩
  have he : W≠0 := by
    intro hx
    have hz : W i 0=0 := congrFun (congrFun hx i) 0
    simp [W,bump] at hz
  have hp := norm_pos_iff.mpr he
  refine ⟨‖W‖⁻¹ • W,fun i j h₁ => h i j ?_,?_⟩
  · exact fun e => h₁ (by simp [e])
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma normalize_deviation (hn : 2≤N) (h : triangular Z) :
    ∃ W∈globe N,Z=‖Z‖ • W := by
  by_cases he : Z=0
  · obtain ⟨W,hw⟩ := exists_unit hn
    exact ⟨W,hw,by simp [he]⟩
  have hp := norm_pos_iff.mpr he
  refine ⟨‖Z‖⁻¹ • Z,⟨fun i j h₁ => h i j ?_,?_⟩,(smul_inv_smul₀ hp.ne' _).symm⟩
  · exact fun e => h₁ (by simp [e])
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma normalize_event (hn : 2≤N) {P : ℝ → Mat N → Prop}
    (h : ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,0<u.1 → P u.1 (u.2 • Z)) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),triangular x.2 → 0<x.1 → P x.1 x.2 := by
  have ht : Tendsto (fun x : ℝ × Mat N => (x.1,‖x.2‖)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    have e := (show Continuous (fun x : ℝ × Mat N => (x.1,‖x.2‖)) by fun_prop).tendsto (0,0)
    rwa [norm_zero] at e
  filter_upwards [ht.eventually h] with x hx hz hd
  obtain ⟨W,hw,he⟩ := normalize_deviation hn hz
  have hh := hx W hw hd
  rwa [←he] at hh

end PL01.Family.Coin.Fixed.Core.Star
