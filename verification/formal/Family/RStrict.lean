import Family.RZoom
/-! Strict minimax separation for two queries on a whole interval of PL parameters. -/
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

def ConvexPL (p : ℝ) (F : Smooth E) :=
  Strong F 0 ∧ PL F p ∧ IsGLB (range F.f) 0

variable {p a s : ℝ}

structure Range (p a s : ℝ) : Prop where
  pos : 0 < p
  lo : 0 < s
  hi : s ≤ 1/10
  root : a^2=1/2
  ap : 0 ≤ a
  ratio : s^6=p/(1-p)
  unit : p=s^6/(1+s^6)

lemma get_range (hp : 0 < p) (h : p ≤ 1/1000001) :
    ∃ s, Range p (√(1/2)) s := by
  have hl : 0 < 1-p := by linarith
  have he : p/(1-p) ∈ Icc ((0:ℝ)^6) ((1/10:ℝ)^6) := by
    constructor
    · norm_num; positivity
    rw [div_le_iff₀ hl]
    linarith
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/10)
    (f:=fun u => u^6) (by fun_prop) he
  change s^6=p/(1-p) at hs'
  refine ⟨s,hp,?_,hs.2,sq_sqrt (by norm_num),sqrt_nonneg _,hs',?_⟩
  · rcases hs.1.eq_or_lt with hu|hu
    · rw [←hu,zero_pow (by decide : 6 ≠ 0)] at hs'
      exact (ne_of_lt (div_pos hp hl) hs').elim
    exact hu
  · rw [eq_div_iff (by positivity : 1+s^6 ≠ 0)]
    rw [eq_div_iff hl.ne'] at hs'
    linarith only [hs']

namespace Range
variable (h : Range p a s)
include h

lemma root_lo : 0.707 ≤ a := by nlinarith only [h.root,h.ap]
lemma root_hi : a ≤ 0.708 := by nlinarith only [h.root,h.ap]

lemma tiny : Small a (s^3) := by
  exact ⟨h.root,by linarith only [h.root_lo],by linarith only [h.root_hi],pow_pos h.lo _,
    (pow_le_pow_left₀ h.lo.le h.hi 3).trans (by norm_num)⟩

lemma short : Short a (s^2) := by
  exact ⟨h.root,h.root_lo,h.root_hi,pow_pos h.lo _,
    (pow_le_pow_left₀ h.lo.le h.hi 2).trans (by norm_num)⟩

lemma convex {F : Smooth E} : ConvexPL p F ↔ Model (s^6) F := by
  unfold ConvexPL Model
  rw [h.unit]

lemma margin :
    loss a (s^3)+3*s^3 ≤ (scheme a (s^2)).gain a (s^2) := by
  unfold loss width mid
  have hi := mul_le_mul_of_nonneg_right h.hi (pow_nonneg h.lo.le 3)
  linarith only [h.short.gain.1,hi,mul_le_mul_of_nonneg_right h.root_lo
    (pow_nonneg h.lo.le 3),pow_nonneg h.lo.le 3]

lemma compare : p*√p ≤ s^3*s^6 := by
  have hd : p ≤ s^6 := by
    rw [h.unit,div_le_iff₀ (by positivity : 0 < 1+s^6)]
    linarith only [sq_nonneg (s^6)]
  have hu : √p ≤ s^3 :=
    (sqrt_le_iff.mpr ⟨pow_nonneg h.lo.le 3,by rw [←pow_mul];exact hd⟩)
  rw [mul_comm p]
  exact mul_le_mul hu hd h.pos.le (pow_nonneg h.lo.le 3)

lemma upper {F : Smooth E} (hF : ConvexPL p F) (hn : F.f 0=1) :
    expected (scheme a (s^2)) F ≤ 1-(scheme a (s^2)).gain a (s^2)*s^6 := by
  have hf : Model ((s^2)^3) F := by rw [←pow_mul];exact h.convex.mp hF
  simpa only [hn,mul_one,←pow_mul] using lottery h.short hf

lemma lower [FiniteDimensional ℝ E] (M : Alg E)
    (hd : Module.finrank ℝ (Submodule.span ℝ {M []}) + 5 ≤ Module.finrank ℝ E) :
    ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧
      1-(scheme a (s^2)).gain a (s^2)*s^6+3*p*√p ≤ F.f (query F M 2) := by
  obtain ⟨F,hF,hn,he⟩ := unit_lower M h.tiny hd
  rw [←pow_mul,show 3*2=(6:ℕ) from rfl] at hF he
  refine ⟨F,h.convex.mpr hF,hn,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_right h.margin (pow_nonneg h.lo.le 6),h.compare]
end Range

/-- For every parameter in the displayed interval, in every dimension at
least six a lottery of two fixed tables strictly beats every deterministic
adaptive method, with a common quantitative margin. All start gaps are one. -/
theorem separation [FiniteDimensional ℝ E] (hp : 0 < p) (ht : p ≤ 1/1000001)
    (hd : 6 ≤ Module.finrank ℝ E) :
    ∃ q : Params, ∃ U : ℝ,
      (∀ F : Smooth E, ConvexPL p F → F.f 0=1 → expected q F ≤ U) ∧
        (∀ M : Alg E, ∃ F : Smooth E, ConvexPL p F ∧ F.f 0=1 ∧
          U+3*p*√p ≤ F.f (query F M 2)) ∧ 0 < 3*p*√p := by
  obtain ⟨s,h⟩ := get_range hp ht
  exact ⟨_,_,fun _ => h.upper,fun M => h.lower M (by have := one_dim (M []);omega),
    by positivity⟩
