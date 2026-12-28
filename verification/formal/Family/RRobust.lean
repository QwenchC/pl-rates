import Family.RNoise
/-! A certified improvement with errors on both replies and both positions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


open Scheme
variable {p s a η δ : ℝ} {F : Smooth E} {u x y : E}

/-- The first reading is obtained before drawing the random branch.
If the gradient test fires both possible results are that reading. -/
def Inexact (F : Smooth E) (η δ : ℝ) (q : Params) (u x y : E) :=
  Read F η 0 u ∧
    ((5*δ ≤ ‖u‖ ∧ x=u ∧ y=u) ∨
      (‖u‖ ≤ 5*δ ∧ Perturbed F η (q.row false) u x ∧ Perturbed F η (q.row true) u y))

lemma Read.early (h : Read F η 0 u) (ht : η ≤ 1/1000)
    (hd : 0 < δ) (hu : 5*δ ≤ ‖u‖) :
    F.f u ≤ F.f 0-12*δ^2 := by
  have hw : 4.99*δ ≤ ‖negGrad F 0‖ := by linarith only [hu,h.size ht,hd]
  have hj := pow_le_pow_left₀ (by positivity) hw 2
  have hz : ‖u-negGrad F 0‖ ≤ 1/1000*‖negGrad F 0‖ :=
    h.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hi := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have he := upper_quad F 0 u
  rw [zero_sub,←show negGrad F 0= -F.g 0 from rfl] at he
  have hk : ‖F.g 0‖=‖negGrad F 0‖ := (norm_neg _).symm
  rw [hk] at he
  linarith only [he,hi,hj,sq_nonneg δ]

namespace Range
variable (h : Range p a s)
include h

lemma tol : s^3/3000 ≤ 1/1000 := by linarith only [h.tiny.tiny]

theorem robust (hf : ConvexPL p F) (hn : F.f 0=1)
    (he : 0 ≤ η) (ht : η ≤ s^3/3000)
    (hi : Inexact F η (s^3) (scheme a (s^2)) u x y) :
    (3*F.f x+F.f y)/4 ≤ 1-(scheme a (s^2)).gain a (s^2)*s^6+s^9 := by
  have hd := pow_pos h.lo 3
  have hs := ht.trans h.tol
  rcases hi with ⟨hr,⟨hu,rfl,rfl⟩|⟨hu,hx,hy⟩⟩
  · linarith only [hn,hr.early hs hd hu,pow_pos h.lo 9,
      mul_le_mul_of_nonneg_right h.short.gain.2 (pow_nonneg h.lo.le 6)]
  have hn' : ‖negGrad F 0‖ ≤ 5.1*s^3 := by linarith only [hr.size_rev hs,hu,hd]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn' 2
  have hl := mul_le_mul ht hh (sq_nonneg _) (by positivity)
  have h₀ := hx.loss hr he hs (valid h.short false) (h.convex.mp hf) (pow_pos h.lo 6)
  have h₁ := hy.loss hr he hs (valid h.short true) (h.convex.mp hf) (pow_pos h.lo 6)
  have hg := h.upper hf hn
  rw [expected,row_output,row_output] at hg
  linarith only [h₀,h₁,hg,hl,pow_pos h.lo 9]

theorem robust_lower [FiniteDimensional ℝ E] (M : Alg E)
    (hd : Module.finrank ℝ (Submodule.span ℝ {M []}) + 5 ≤ Module.finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧
      1-(scheme a (s^2)).gain a (s^2)*s^6+s^9+2*p*√p ≤ F.f (query F M 2) := by
  obtain ⟨F,hF,hn,he⟩ := unit_lower M h.tiny hd
  rw [←pow_mul,show 3*2=(6:ℕ) from rfl] at hF he
  refine ⟨F,h.convex.mpr hF,hn,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right h.margin (pow_nonneg h.lo.le 6),h.compare]
end Range

/-- Relative first and second gradient errors and simultaneous coefficient
rounding. Comparison is with noiseless deterministic adaptive algorithms. -/
theorem robust_separation [FiniteDimensional ℝ E] (hp : 0 < p) (ht : p ≤ 1/1000001)
    (hd : 6 ≤ Module.finrank ℝ E) :
    ∃ q : Params, ∃ δ U : ℝ, 0 < δ ∧ δ^2=p/(1-p) ∧
      (∀ F : Smooth E, ConvexPL p F → F.f 0=1 →
       ∀ (η : ℝ), 0 ≤ η → η ≤ δ/3000 → ∀ u x y,
         Inexact F η δ q u x y → (3*F.f x+F.f y)/4 ≤ U) ∧
      (∀ M : Alg E, ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧
         U+2*p*√p ≤ F.f (query F M 2)) ∧ 0 < 2*p*√p := by
  obtain ⟨s,h⟩ := get_range hp ht
  exact ⟨_,_,_,pow_pos h.lo 3,by rw [←pow_mul];exact h.ratio,
    fun _ hf hn _ he hu _ _ _ => h.robust hf hn he hu,
    fun M => h.robust_lower M (by have := one_dim (M []);omega),by positivity⟩
