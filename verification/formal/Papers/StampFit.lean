import Papers.StampRect
import Papers.StampHook
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

@[fun_prop] lemma poly_cont (l : List ℤ) : Continuous (fun x => poly x l) := by
  induction l with
  | nil => simp only [poly]; fun_prop
  | cons a l ih => simp only [poly]; fun_prop

lemma sum_fit (l : List ℤ) : Fit (fun x _ => poly x l) (fun x _ => sumP x l) := by
  refine ⟨(poly_cont _).comp continuous_fst,fun A B p h => ?_⟩
  rwa [val_sum] at h

namespace Rule
variable (D : Rule)

lemma hook_fit (hd : 0<D.d) (hk : 0<D.k)
    (hs : ∀ t, (D.d:ℝ)*grad t D.F=D.b*(poly t D.L-poly t D.E)) :
    Fit D.path.chord D.hook := by
  constructor
  · simp only [path,chord]
    fun_prop
  intro A B p h
  have h₁ : (0:ℝ)<D.d := by exact_mod_cast hd
  have h₂ : (0:ℝ)<D.k := by exact_mod_cast hk
  have h₃ := mul_nonneg (sq_nonneg (A.val p-B.val p)) h
  rw [D.chord_identity hd hk hs] at h₃
  exact nonneg_of_mul_nonneg_right h₃ (by positivity)

lemma establish (hb : 0<D.b) (hd : 0<D.d)
    (hl : ∀ x∈Icc (0:ℝ) 1,0≤poly x D.L) (hr : ∀ x∈Icc (0:ℝ) 1,0≤poly x D.R)
    (he : ∀ x∈Icc (0:ℝ) 1,0≤poly x D.E) (hL : poly 1 D.L=0) (hE : poly 1 D.E=0)
    (hc : Box D.path.chord 0 1 0 1) : D.path.Good := by
  refine ⟨by simp only [path]; positivity,?_,?_,rectangle hc⟩
  · intro x hx
    exact ⟨div_nonneg (hl x hx) (Nat.cast_nonneg _),div_nonneg (hr x hx) (Nat.cast_nonneg _),
      div_nonneg (he x hx) (Nat.cast_nonneg _)⟩
  simp [path,hL,hE]
end Rule

end PL01.Family.Coin.Noise.Stamp
