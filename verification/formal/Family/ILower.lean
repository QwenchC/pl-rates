import Family.ITrace
/-! Closed product lower bound for every prescribed query budget. -/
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
variable {n k : ℕ} {M : Alg E} {v w p : ℝ} [FiniteDimensional ℝ E]

theorem interior (hH : 0 < H) (hv : 0 < v) (hw : 0 < w)
    (hM : finrank ℝ (ℝ ∙ M []) ≤ k) (hd : 2*n+k+1 ≤ finrank ℝ E) :
    ∃ r, Trace M n k (v+n*w) H ((share w^2)^n*(share v*H)) r := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    exact ⟨H,first_axis hH hv hM (by omega)⟩
  | succ n ih =>
    obtain ⟨r,t⟩ := ih (by omega)
    have he := share_pos hv
    have hl := share_pos hw
    have u := next_axis t (by positivity) hw hd
    rw [show v+((n+1:ℕ):ℝ)*w=v+n*w+w by push_cast;ring,pow_succ',mul_assoc]
    exact ⟨_,u⟩

def product (v w : ℝ) (n : ℕ) := share v^2*(share w^2)^n

theorem box_lower (hv : 0 < v) (hw : 0 < w) (he : ε=2*v+n*w)
    (hM : finrank ℝ (ℝ ∙ M []) ≤ k) (hd : 2*(n+1)+k+1 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Class ε F ∧ product v w n*F.f 0 ≤ F.f (query F M (n+1)) := by
  let H := (1+ε)/2
  have hh : 0 < H := by unfold H;rw [he];positivity
  have hx := share_pos hv
  have hy := share_pos hw
  obtain ⟨r,t⟩ := interior hh hv hw hM (show 2*n+k+1 ≤ finrank ℝ E by omega)
  have u := next_axis t (by positivity) hv hd
  rw [show v+n*w+v=ε by linarith only [he]] at u
  obtain ⟨F,hF,hb⟩ := u.result
  refine ⟨F,hF,?_⟩
  have hf : F.f 0=H := by unfold H;linarith only [hF.2.2.2.2]
  rw [hf]
  refine (le_of_eq ?_).trans hb
  unfold product
  ring

/-- The number n counts interior directions, so the oracle cost is n+1. -/
def mass (n : ℕ) := (n:ℝ)+√2

lemma mass_pos (n : ℕ) : 0 < mass n := by unfold mass;positivity

def wide (ε : ℝ) (n : ℕ) := ε/(√2*mass n)
def narrow (ε : ℝ) (n : ℕ) := ε/mass n

lemma allocations (h : 0 < ε) (n : ℕ) :
    0 < wide ε n ∧ 0 < narrow ε n ∧ ε=2*wide ε n+n*narrow ε n := by
  have hs := mass_pos n
  unfold wide narrow
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  unfold mass
  nlinarith only [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]

theorem adversary (h : 0 < ε) (M : Alg E) (hd : 2*(n+1)+2 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Class ε F ∧
      product (wide ε n) (narrow ε n) n*F.f 0 ≤ F.f (query F M (n+1)) := by
  obtain ⟨hv,hw,he⟩ := allocations h n
  exact box_lower hv hw he (one_dim _) (by omega)

theorem anchored (h : 0 < ε) (M : Alg E) (hm : M []=0) (hd : 2*(n+1)+1 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Class ε F ∧
      product (wide ε n) (narrow ε n) n*F.f 0 ≤ F.f (query F M (n+1)) := by
  obtain ⟨hv,hw,he⟩ := allocations h n
  exact box_lower hv hw he (k:=0) (by rw [hm,span_zero_singleton,finrank_bot]) (by omega)

lemma share_sq_loss (hv : 0 < v) : 1-share v^2 ≤ 2/v := by
  unfold share
  field_simp
  nlinarith only [hv]

lemma loss (hv : 0 < v) (hw : 0 < w) (n : ℕ) : 1-product v w n ≤ 2/v+n*(2/w) := by
  have hx := share_pos hw
  have hq : share w^2 ≤ 1 := by nlinarith [share_lt hw]
  induction n with
  | zero => simpa [product] using share_sq_loss hv
  | succ n ih =>
    have := share_pos hv
    have hh : share v^2 ≤ 1 := by nlinarith [share_lt hv]
    have hl : product v w n ≤ 1 :=
      by
        unfold product
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq)).trans hh
    rw [show product v w (n+1)=product v w n*share w^2 by unfold product;rw [pow_succ _ n,mul_assoc]]
    push_cast
    linarith only [ih,share_sq_loss hw,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hq)]

theorem linear_lower (h : 0 < ε) (n : ℕ) :
    1-2*(mass n)^2/ε ≤ product (wide ε n) (narrow ε n) n := by
  obtain ⟨hv,hw,_⟩ := allocations h n
  have e : 2/wide ε n+n*(2/narrow ε n)=2*(mass n)^2/ε := by
    have hm := mass_pos n
    unfold narrow wide
    field_simp
    unfold mass
    ring
  linarith only [loss hv hw n,e]
