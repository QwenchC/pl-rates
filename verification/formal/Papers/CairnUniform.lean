import Papers.CairnInput
import Papers.LoomCompact
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

lemma uniform {Y : Type} [TopologicalSpace Y] {S : Set Y} {P : ℝ → Y → Prop}
    (h : IsCompact S) (h₀ : ∀ u∈S,∀ᶠ z in 𝓝 ((0:ℝ),u),P z.1 z.2) :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ u∈S,P s u := Fixed.Core.Star.uniform h h₀

lemma pos_region {Y : Type} [TopologicalSpace Y] {S : Set Y} {f : ℝ → Y → ℝ}
    (h : IsCompact S) (hc : Continuous (fun z : ℝ × Y => f z.1 z.2))
    (hp : ∀ u∈S,0<f 0 u) : ∀ᶠ s in 𝓝 (0:ℝ),∀ u∈S,0<f s u :=
  uniform h fun u hu => (hc.continuousAt (x:=(0,u))).eventually (lt_mem_nhds (hp u hu))

lemma strict_region {Y : Type} [TopologicalSpace Y] {S : Set Y} {f g : ℝ → Y → ℝ}
    (h : IsCompact S) (hf : Continuous (fun z : ℝ × Y => f z.1 z.2))
    (hg : Continuous (fun z : ℝ × Y => g z.1 z.2))
    (hp : ∀ u∈S,f 0 u<g 0 u) : ∀ᶠ s in 𝓝 (0:ℝ),∀ u∈S,f s u<g s u :=
  uniform h fun u hu => (hf.continuousAt (x:=(0,u))).eventually_lt
    hg.continuousAt (hp u hu)

section
variable {T : Type} [TopologicalSpace T] {a b w : T → ℝ} {p : T → D.Id → ℝ}

@[fun_prop] lemma continuous_spike (D : Deck) (γ : ℝ) (ha : Continuous a) :
    Continuous (fun z => D.spike γ (a z)) := by unfold spike amplitude;fun_prop
@[fun_prop] lemma continuous_tail (D : Deck) (γ : ℝ) (ha : Continuous a) :
    Continuous (fun z => D.tail γ (a z)) := by unfold tail;fun_prop
@[fun_prop] lemma continuous_barrier (γ : ℝ) (ha : Continuous a) (hb : Continuous b) (hw : Continuous w) :
    Continuous (fun z => barrier γ (a z) (b z) (w z)) := by unfold barrier edge extra bill;fun_prop
@[fun_prop] lemma continuous_bal (hp : Continuous p) :
    Continuous (fun z => D.balance (p z)) := by unfold balance push Pbar avg;fun_prop
@[fun_prop] lemma continuous_track (ha : Continuous a) (hp : Continuous p) :
    Continuous (fun z => D.track (a z) (p z)) := by unfold track b₀ clock avg;fun_prop
@[fun_prop] lemma continuous_reply (γ : ℝ) (ha : Continuous a) (hp : Continuous p) :
    Continuous (fun z => D.reply γ (a z) (p z)) := by unfold reply diff Rbar avg;fun_prop
end

lemma zero_reply (D : Deck) (γ : ℝ) (ρ : D.Id → ℝ) :
    D.reply γ 0 ρ=quad ((1-D.b₀ ρ)*X) (D.b₀ ρ*Y) 0 0 := by
  rw [reply,track,diff,D.spike_base,D.tail_base]
  simp only [quad,zero_mul,zero_div,sub_zero,zero_smul,add_zero,zero_pow (by norm_num : 2≠0)]
  module
lemma norm_reply (D : Deck) (γ : ℝ) (ρ : D.Id → ℝ) :
    ‖D.reply γ 0 ρ‖=baseNorm (D.b₀ ρ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
  rw [D.zero_reply,sq_quad,sq_sqrt (by positivity)]
  ring
lemma zero_barrier (γ q r : ℝ) : barrier γ 0 q r=quad 0 0 X 0 := by
  simp [barrier,edge]
lemma norm_barrier (γ q r : ℝ) : ‖barrier γ 0 q r‖=X := by
  apply (sq_eq_sq₀ (norm_nonneg _) xp.le).mp
  rw [zero_barrier,sq_quad]
  ring

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
