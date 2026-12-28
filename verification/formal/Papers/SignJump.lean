import Papers.SignGerm
/-! A signed index at a real root. Removable common powers contribute zero. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

def swing (p : ℝ[X]) (x : ℝ) := edge p (𝓝[>] x)-edge p (𝓝[<] x)
def jump (p q : ℝ[X]) (x : ℝ) :=
  if q≠0 ∧ rootMultiplicity x q < rootMultiplicity x p then swing (p*q) x else 0

lemma swing_congr (h : ∀ᶠ t in 𝓝[≠] x, hue p t=hue q t) : swing p x=swing q x := by
  rw [swing,swing,edge_mp (h.filter_mono (nhdsGT_le_nhdsNE x)),
    edge_mp (h.filter_mono (nhdsLT_le_nhdsNE x))]

lemma swing_zero (h : eval x p ≠ 0) : swing p x=0 := by
  have e (L : Filter ℝ) [L.NeBot] (hL : L ≤ 𝓝 x) : edge p L=hue p x :=
    edge_eq ((steady h).filter_mono hL)
  rw [swing,e _ nhdsWithin_le_nhds,e _ nhdsWithin_le_nhds,sub_self]

@[simp] lemma jump_base (q : ℝ[X]) (x : ℝ) : jump 0 q x=0 := by simp [jump]
@[simp] lemma jump_null (p : ℝ[X]) (x : ℝ) : jump p 0 x=0 := by simp [jump]

lemma jump_zero (h : eval x p≠0) (q : ℝ[X]) : jump p q x=0 := by
  have e : ¬p.IsRoot x := h
  simp [jump,rootMultiplicity_eq_zero e]

lemma jump_all (hp : p≠0) (hq : eval x q≠0) : jump p q x=swing (p*q) x := by
  by_cases he : eval x p=0
  · have u : ¬q.IsRoot x := hq
    have v : q≠0 := by rintro rfl;simp at hq
    rw [jump,rootMultiplicity_eq_zero u,ite_eq_left ⟨v,(rootMultiplicity_pos hp).mpr he⟩]
  rw [jump_zero he,swing_zero (by rw [eval_mul];exact mul_ne_zero he hq)]

lemma swing_cancel (p q : ℝ[X]) (x : ℝ) :
    swing ((X-C x)*p*((X-C x)*q)) x=swing (p*q) x := by
  apply swing_congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : t-x≠0 := sub_ne_zero.mpr ht
  rw [show (X-C x)*p*((X-C x)*q)=(X-C x)^2*(p*q) by ring,
    hue,eval_mul,eval_pow,eval_sub,eval_X,eval_C,tint_mul,tint_pos (sq_pos_of_ne_zero he),one_mul]
  rfl

lemma jump_cancel (p q : ℝ[X]) (x : ℝ) :
    jump ((X-C x)*p) ((X-C x)*q) x=jump p q x := by
  by_cases hp : p=0
  · simp [hp]
  by_cases hq : q=0
  · simp [hq]
  have h := X_sub_C_ne_zero x
  simp only [jump,rootMultiplicity_mul (mul_ne_zero h hp),rootMultiplicity_mul (mul_ne_zero h hq),
    ne_eq,mul_ne_zero h hq,hq,not_false_eq_true,true_and,add_lt_add_iff_left,swing_cancel]

lemma jump_cancel_pow (p q : ℝ[X]) (x : ℝ) (n : ℕ) :
    jump ((X-C x)^n*p) ((X-C x)^n*q) x=jump p q x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc (X-C x) _ q,jump_cancel,ih]

end PL01.Family.RealSigns
