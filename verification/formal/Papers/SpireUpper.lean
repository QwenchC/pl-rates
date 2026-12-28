import Papers.SpireSpending
import Papers.StepResult
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
universe u₁
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Smooth E} {P : E → ℝ → E}
open Interp

lemma Point.upper (K : Point k δ B A) (hk : k<N) (h : tight δ B A)
    (hF : Model (δ^2) F) (h0 : F.f 0=1) :
    output F (absolute (lift (table B))) N ≤ 1-δ^2*earn B := by
  have h₁ := K.upper_scaled hk (prepare K.price.pos rfl hF h0) h
  rw [scaled_f,smul_zero,h0,scaled_out,←sub_div] at h₁
  linarith only [(le_div_iff₀ (sq_pos_of_pos K.price.pos)).mp h₁]

lemma earn_cda {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
    {P : E → Slot N} (h : ContDiffAt ℝ ω P x₀) :
    ContDiffAt ℝ ω (fun t => earn (P t)) x₀ :=
  (mult_cda h).mul (contDiffAt_const.mul ((total_cda h.fst).pow 2))

namespace Germ
variable (R : Germ N k)

def value (δ : ℝ) := 1-δ^2*earn (R.block δ)

lemma tight_event : ∀ᶠ δ in 𝓝 (0:ℝ),tight δ (R.block δ) (R.row δ) := by
  have hp := R.data.spent
  have he : ContDiffAt ℝ ω (fun t => earn (R.block t)*allowance t (R.row t)) 0 := by
    have hf := first_cda R.varies
    have ht := R.varies.t
    have hd := total_cda (theta_cda R.varies)
    have h₁ := (ht.div hf hp.ne')
    have h₂ : ContDiffAt ℝ ω (fun t : ℝ => t) 0 := contDiffAt_id
    exact (earn_cda R.analytic).mul ((h₂.pow 2).add ((h₁.mul h₂).mul hd))
  have h : earn (R.block 0)*allowance 0 (R.row 0)<1/2 := by norm_num [allowance]
  exact (he.continuousAt.eventually (gt_mem_nhds h)).mono fun _ e => e.le

theorem upper : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ (E : Type u₁) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (F : Smooth E),Model (δ^2) F → F.f 0=1 →
    output F (absolute (lift (table (R.block δ)))) N≤R.value δ := by
  filter_upwards [R.points,R.tight_event.filter_mono nhdsWithin_le_nhds] with δ h h₁
  exact fun _ _ _ _ _ hF h₀ => h.upper R.hk h₁ hF h₀

theorem bound :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Core.Steps.detValue (δ^2/(1+δ^2)) N≤R.value δ ∧
      Wm (δ^2/(1+δ^2)) N 1≤R.value δ := by
  filter_upwards [Germ.upper.{0} R,self_mem_nhdsWithin] with δ h hd
  have h₀ := mem_Ioi.mp hd
  have ht : 0<N := by have := R.hn;omega
  have hv : R.value δ ∈ values (δ^2/(1+δ^2)) N 1 := by
    refine ⟨fun _ => absolute (lift (table (R.block δ))),fun _ => 1,
      fun _ => zero_le_one,by simp,?_⟩
    intro E _ _ _ F hF h0
    rw [Fin.sum_univ_one,one_mul]
    exact h _ _ hF h0
  exact ⟨Steps.dominates ht h₀ rfl hv,
    csInf_le ⟨_,fun _ hx => Steps.dominates ht h₀ rfl hx⟩ hv⟩
end Germ

end PL01.Family.Coin.Fixed.Core.Star
