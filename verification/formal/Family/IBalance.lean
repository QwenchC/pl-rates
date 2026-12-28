import Family.IAlgorithm
/-! Optimizing the potential and sandwiching the minimax value. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {ρ d p δ : ℝ} {n : ℕ} {F : Smooth E}

def load (p : ℝ) (n : ℕ) := √(6*p*mass n*(n+1:ℕ))
def damping (p : ℝ) (n : ℕ) := load p n/(3*(n+1:ℕ)*(1+load p n))
def first (p : ℝ) (n : ℕ) := 2*p*(mass n)^2
def rate (p : ℝ) (n : ℕ) := 1-first p n/((1+load p n)^2+first p n)

lemma load_data (hp : 0 < p) (n : ℕ) :
    0 < load p n ∧ load p n^2=6*p*mass n*(n+1:ℕ) ∧ 0 < first p n := by
  have hs := mass_pos n
  unfold first load
  exact ⟨by positivity,Real.sq_sqrt (by positivity),by positivity⟩

lemma tuned (hp : 0 < p) (n : ℕ) :
    0 < damping p n ∧ decay (damping p n) (n+1)=1/(1+load p n) ∧
    0 < decay (damping p n) (n+1) := by
  have ht := (load_data hp n).1
  have he : decay (damping p n) (n+1)=1/(1+load p n) := by
    unfold decay damping
    field_simp
    ring
  exact ⟨by unfold damping;positivity,he,by rw [he];positivity⟩

lemma tuned_price (hp : 0 < p) (n : ℕ) :
    share (price p (decay (damping p n) (n+1)) (damping p n) (mass n))=rate p n := by
  have hs := mass_pos n
  obtain ⟨ht,he,hh⟩ := load_data hp n
  have hj : price p (decay (damping p n) (n+1)) (damping p n) (mass n)=
      (1+load p n)^2/first p n := by
    rw [(tuned hp n).2.1]
    unfold price damping first
    field_simp
    linarith only [he,congrArg (fun t => t*load p n) he]
  rw [hj]
  unfold rate share
  field_simp
  ring

/-- A fixed-coefficient method for any number of queries. No assumption on
the location, uniqueness or attainment of minimizers is used. -/
theorem method (H : Strong F 0) (hpl : PL F p) (hp : 0 < p)
    (h₀ : 0 ≤ F.f 0) (n : ℕ) :
    F.f (query F (scheme (damping p n) n) (n+1)) ≤ rate p n*F.f 0 := by
  obtain ⟨hr,_,hd⟩ := tuned hp n
  rw [←tuned_price hp n]
  exact guarantee H hpl hp h₀ hr hd

variable [FiniteDimensional ℝ E]

theorem sandwich (h : 0 < ε) (hd : 2*(n+1)+2 ≤ finrank ℝ E) :
    product (wide ε n) (narrow ε n) n ≤ minimax E ε (n+1) ∧
    minimax E ε (n+1) ≤ rate (1/(1+ε)) n := by
  have hp : 0 < 1/(1+ε) := by positivity
  have upper : rate (1/(1+ε)) n ∈ methods E ε (n+1) := by
    refine ⟨scheme (damping (1/(1+ε)) n) n,?_⟩
    exact fun F H => method H.1 H.2.1 hp (H.2.2.1 _) n
  have bot : product (wide ε n) (narrow ε n) n ∈ lowerBounds (methods E ε (n+1)) := by
    rintro t ⟨M,hM⟩
    obtain ⟨F,hF,hb⟩ := adversary h M hd
    exact le_of_mul_le_mul_right (hb.trans (hM F hF)) (by linarith only [hF.2.2.2.2,h])
  exact ⟨le_csInf ⟨_,upper⟩ bot,csInf_le ⟨_,bot⟩ upper⟩

lemma mass_order (n : ℕ) : ((n+1:ℕ):ℝ) ≤ mass n ∧ 2 ≤ mass n^2 := by
  have h : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold mass
  push_cast
  refine ⟨by linarith,?_⟩
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2,
    show 0 ≤ (n:ℝ) by positivity,sq_nonneg (n:ℝ)]

lemma rate_error (hp : 0 < p) (h : first p n ≤ 1) :
    rate p n ≤ 1-first p n+8*first p n*√(first p n) := by
  have hm := mass_pos n
  obtain ⟨ht,he,hh⟩ := load_data hp n
  have ht' : load p n^2 ≤ 3*first p n := by
    unfold first
    linarith only [he,mul_le_mul_of_nonneg_left (mass_order n).1 (mul_pos hp hm).le]
  have h₀ := Real.sqrt_nonneg (first p n)
  have h₁ := Real.sq_sqrt hh.le
  have h₂ : load p n ≤ 2*√(first p n) := by nlinarith only [ht',h₀,h₁,hh,ht]
  have h₃ : first p n ≤ √(first p n) := by nlinarith only [h₁,h₀,h,hh]
  let T := (1+load p n)^2+first p n
  have hT : 1 ≤ T := by unfold T; nlinarith only [ht,hh,sq_nonneg (load p n)]
  have hu : T-1 ≤ 8*√(first p n) := by unfold T;linarith only [ht',h₂,h₃]
  have e : first p n-8*first p n*√(first p n) ≤ first p n/T := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hT)]
    linarith only [mul_le_mul_of_nonneg_left hu hh.le,
      mul_le_mul_of_nonneg_left hT (mul_nonneg hh.le h₀)]
  change 1-first p n/T ≤ _
  linarith only [e]

lemma lower_error (h : 0 < ε) (he : p=1/(1+ε)) (hi : first p n ≤ 1) :
    1-first p n-8*first p n*√(first p n) ≤ 1-2*(mass n)^2/ε := by
  have hp : 0 < p := by rw [he];positivity
  have hh := (load_data hp n).2.2
  have h₀ := Real.sqrt_nonneg (first p n)
  have h₁ := Real.sq_sqrt hh.le
  have h₂ : 4*p ≤ first p n := by
    unfold first
    linarith only [mul_le_mul_of_nonneg_left (mass_order n).2 hp.le]
  have h₃ : first p n ≤ √(first p n) := by nlinarith only [h₁,h₀,hi,hh]
  have h₄ : 1/ε ≤ 2*p := by
    have hl : 4/(1+ε) ≤ 1 := by
      rw [show 4/(1+ε)=4*p by rw [he];ring]
      exact h₂.trans hi
    rw [div_le_iff₀ (by positivity)] at hl
    rw [he]
    field_simp
    linarith
  have e : 2*(mass n)^2/ε=first p n*(1+1/ε) := by
    unfold first
    rw [he]
    field_simp
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (show 1/ε ≤ 8*√(first p n) by
    linarith only [h₀,h₂,h₃,h₄]) hh.le]

/-- A uniform finite-budget expansion, with an explicit quantitative remainder. -/
theorem expansion (h : 0 < ε) (he : p=1/(1+ε)) (hi : first p n ≤ 1)
    (hd : 2*(n+1)+2 ≤ finrank ℝ E) :
    |minimax E ε (n+1)-(1-first p n)| ≤ 8*first p n*√(first p n) := by
  have hp : 0 < p := by rw [he];positivity
  obtain ⟨hl,hu⟩ := sandwich h hd
  rw [←he] at hu
  rw [abs_le]
  constructor
  · linarith only [hl,linear_lower h n,lower_error h he hi]
  · linarith only [hu,rate_error hp hi]
