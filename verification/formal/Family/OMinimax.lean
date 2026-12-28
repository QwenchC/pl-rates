import Family.OTrack
/-! A fixed-value deterministic minimax problem for convex global PL objectives. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open Module Submodule
variable {ε b r z : ℝ} {f : Smooth E} {M : Alg E} {n : ℕ}

def gdAlg (h : ℝ) : Alg E := List.foldl (fun x u => x-h • u.2) (0:E)

lemma gd_query (h : ℝ) (F : Smooth E) (n : ℕ) :
    query F (gdAlg h) n=(step F h)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',←ih]
    simp only [query,play,gdAlg,List.foldl_append,List.foldl_cons,List.foldl_nil,response,step]

def Class (ε : ℝ) (f : Smooth E) : Prop :=
    Strong f 0 ∧ PL f (1/(1+ε)) ∧ (∀ x, 0 ≤ f.f x) ∧ (∃! x, f.f x=0) ∧
    2*f.f 0=1+ε

def methods (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (n : ℕ) :=
  {u : ℝ | ∃ M : Alg E, ∀ f : Smooth E, Class ε f → f.f (query f M n) ≤ u*f.f 0}

def minimax (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (n : ℕ) := sInf (methods E ε n)

lemma Hard.admissible (H : Hard M n ε 1 r f) : Class ε f ∧
    r^(2*n)*f.f 0 ≤ f.f (query f M n) := by
  have h := H.initial
  have hi := H.bound
  simp only [one_pow,mul_one] at h hi
  exact ⟨⟨H.convex,H.global,H.nonneg,H.unique,h⟩,by
    linarith only [hi,congrArg (fun t => t*r^(2*n)) h]⟩

lemma gd_guarantee (he : 0 < ε) (hz : arctan z+z/ε=π/4) (n : ℕ)
    (F : Smooth E) (hp : PL F (1/(1+ε))) (hc : Strong F 0) (hn : ∀ x, 0 ≤ F.f x) :
    F.f (query F (gdAlg (bestStep (1/(1+ε)) 0)) n) ≤ z^(2*n)*F.f 0 := by
  let p := 1/(1+ε)
  have h : 0 < p := by unfold p;positivity
  have h' : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have heq : arctan z+p/(1-p)*z=π/4 := by
    have hd : 0 < 1-p := sub_pos.mpr h'
    rw [show p/(1-p)*z=z/ε by field_simp;unfold p;field_simp;ring]
    exact hz
  have hh := (exact_rate (convex_interior h h').valid (bestStep p 0)).upper F hp hc hn 0 n
  rw [(convex_best h h' heq).2,←pow_mul] at hh
  rw [gd_query]
  exact hh

variable [FiniteDimensional ℝ E]

theorem from_origin (R : Rate ε 1 r) (M : Alg E) (h : M []=0)
    (hd : 2*n+1 ≤ finrank ℝ E) :
    ∃ f : Smooth E, Class ε f ∧ r^(2*n)*f.f 0 ≤ f.f (query f M n) := by
  obtain ⟨f,hf⟩ := lower (n:=n) R M (k:=0) (by rw [h,span_zero_singleton,finrank_bot])
    (by omega)
  exact ⟨f,hf.admissible⟩

theorem adaptive (R : Rate ε 1 r) (M : Alg E) (hd : 2*n+2 ≤ finrank ℝ E) :
    ∃ f : Smooth E, Class ε f ∧ r^(2*n)*f.f 0 ≤ f.f (query f M n) := by
  obtain ⟨f,hf⟩ := lower (n:=n) R M (one_dim (M [])) (by omega)
  exact ⟨f,hf.admissible⟩

theorem between (R : Rate ε 1 r) (hz : arctan z+z/ε=π/4) (hd : 2*n+2 ≤ finrank ℝ E) :
    r^(2*n) ≤ minimax E ε n ∧ minimax E ε n ≤ z^(2*n) := by
  have upper : z^(2*n) ∈ methods E ε n := by
    refine ⟨gdAlg (bestStep (1/(1+ε)) 0),?_⟩
    exact fun f h => gd_guarantee R.pos hz n f h.2.1 h.1 h.2.2.1
  have bot : r^(2*n) ∈ lowerBounds (methods E ε n) := by
    rintro t ⟨M,hM⟩
    obtain ⟨f,hf,hl⟩ := adaptive R M hd
    exact le_of_mul_le_mul_right (hl.trans (hM f hf)) (by linarith [hf.2.2.2.2,R.pos])
  exact ⟨le_csInf ⟨_,upper⟩ bot,csInf_le ⟨_,bot⟩ upper⟩

theorem optimal_root (he : 0 < ε) : ∃! z : ℝ, arctan z+z/ε=π/4 := by
  let p := 1/(1+ε)
  have h : 0 < p := by unfold p;positivity
  have h' : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd : 0 < 1-p := sub_pos.mpr h'
  have eq (x : ℝ) : x/ε=p/(1-p)*x := by field_simp;unfold p;field_simp;ring
  simp_rw [eq]
  exact convex_optimum_exists h h'

lemma optimal_range (he : 0 < ε) (hz : arctan z+z/ε=π/4) :
    0 < z ∧ z < ε := by
  have h : 0 < z := by
    by_contra! h
    linarith only [hz,arctan_le_zero.mpr h,div_nonpos_of_nonpos_of_nonneg h he.le,pi_pos]
  exact ⟨h,(div_lt_one he).mp (by linarith only [hz,arctan_pos.mpr h,Real.pi_lt_four])⟩

lemma above_linear (he : 0 < ε) (hz : arctan z+z/ε=π/4) :
    z ≤ ε/(1+ε)*(π/4+ε^3) := by
  obtain ⟨hp,hl⟩ := optimal_range he hz
  have hh := Real.sin_le (show 0 ≤ 2*arctan z by have := arctan_pos.mpr hp;positivity)
  rw [sin_two_mul,sin_arctan,cos_arctan,←mul_div_assoc 2 z,div_mul_div_comm,←sq,
    Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at hh
  have hi : z-z^3 ≤ arctan z := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+z^2 by positivity)
    linarith only [hh,show 0 ≤ z^5 by positivity]
  have hj := pow_le_pow_left₀ hp.le hl.le 3
  have hk := mul_le_mul_of_nonneg_left (show z+z/ε ≤ π/4+ε^3 by linarith only [hi,hj,hz]) he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hk]
