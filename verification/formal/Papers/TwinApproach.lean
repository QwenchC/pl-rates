import Papers.TwinDrift
import Papers.TwinImpact
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

structure Approach (L : Filter ι) (X : ι → RunSpace N) (h : ι → ℝ) (Z : Mat N) (a b : ℝ) : Prop where
  point : Tendsto X L (𝓝 ((0,0),Z))
  zero : Tendsto h L (𝓝 0)
  nz : ∀ᶠ j in L, h j≠0
  positive : ∀ᶠ j in L, 0<(X j).1.1
  first : Tendsto (fun j => (X j).1.1/h j) L (𝓝 a)
  second : Tendsto (fun j => (X j).1.2/h j) L (𝓝 b)

lemma response_limit (K : Germ N k) (i : ℕ) (p : Ix N) (η : ℝ) (Z : Mat N) :
    Tendsto (fun x : RunSpace N => response i (K.block x.1.1) (adjust p η x.2)
      (wind p η x.2) x.1.2) (𝓝 ((0,0),Z))
      (𝓝 (response i (initial N) (adjust p η Z) (wind p η Z) 0)) := by
  have hd : ContDiffAt ℝ ω (fun x : RunSpace N => x.1.1) ((0,0),Z) := by fun_prop
  obtain ⟨hp,hl⟩ := block_cont K hd rfl
  have ht : ContDiffAt ℝ ω (fun x : RunSpace N => x.1.2) ((0,0),Z) := by fun_prop
  have hv := adjust_cda p η (show ContDiffAt ℝ ω (fun x : RunSpace N => x.2) ((0,0),Z) by fun_prop)
  have ho := wind_cda p η (show ContDiffAt ℝ ω (fun x : RunSpace N => x.2) ((0,0),Z) by fun_prop)
  have he := (strain_cda hp hv ho ht hl).prodMk (change_cda hp hv ho ht hl i)
  simpa only [response,K.initial_eq] using he.continuousAt.tendsto

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma small : Tendsto (fun j => (X j).1.1) L (𝓝 0) :=
  (continuousAt_fst.fst.tendsto.comp I.point)

lemma right : Tendsto (fun j => (X j).1.1) L (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨I.small,I.positive⟩

lemma line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0) :
    Tendsto (fun j => (h j)⁻¹ • (f (X j).1.1-f 0)) L (𝓝 (a • v)) := by
  apply (I.first.smul ((slope_right hf).comp I.right)).congr'
  filter_upwards [I.positive] with j hj
  rw [Function.comp_apply,smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ hj.ne',one_div]

lemma all (K : Germ N k) (p : Ix N) (η : ℝ) (i : ℕ) :
    Tendsto (fun j => data K i p η (X j)) L (𝓝 (atZero N i)) :=
  (data_limit K i p η Z).comp I.point

lemma panel_lim (K : Germ N k) (p : Ix N) (η : ℝ) (i : ℕ) :
    Tendsto (fun j => (data K i p η (X j)).2) L (𝓝 (typical N i)) :=
  continuousAt_snd.tendsto.comp (I.all K p η i)

lemma change (K : Germ N k) (p : Ix N) (η : ℝ) (hi : i≤N) :
    Tendsto (fun j => (h j)⁻¹ • ((data K i p η (X j)).2-issue i (K.block (X j).1.1))) L
      (𝓝 (b • response i (initial N) (adjust p η Z) (wind p η Z) 0)) := by
  apply (I.second.smul ((response_limit K i p η Z).comp I.point)).congr'
  filter_upwards with j
  rw [Function.comp_apply,data,reply_diff hi,smul_smul,div_eq_inv_mul]

end Approach

end PL01.Family.Coin.Fixed.Core.Star
