import PL01.Optimal
/-! Proof-producing arctangent enclosures. An integer certifies an approximation
of tan(arctan(x)/2^60). Every subsequent doubling is rounded in a known direction.
The checks are reduced by the kernel with exact natural-number arithmetic. -/
open Real
noncomputable section
namespace PL01.Numeric

lemma small_atan {x : ℝ} (hx : 0 ≤ x) : x-x^3 ≤ arctan x ∧ arctan x ≤ x := by
  have h : Monotone (fun y : ℝ => arctan y - (y-y^3)) := by
    have hd (y : ℝ) : HasDerivAt (fun u => arctan u - (u-u^3))
        (1/(1+y^2)-(1-3*y^2*1)) y :=
      (hasDerivAt_arctan y).sub ((hasDerivAt_id' y).sub ((hasDerivAt_id' y).pow 3))
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    field_simp
    nlinarith [sq_nonneg (y^2)]
  have h' : Monotone (fun y : ℝ => y-arctan y) := by
    have hd (y : ℝ) : HasDerivAt (fun u => u-arctan u) (1-1/(1+y^2)) y :=
      (hasDerivAt_id' y).sub (hasDerivAt_arctan y)
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    field_simp
    nlinarith
  have h1 := h hx
  have h2 := h' hx
  simp only [arctan_zero,zero_pow (by decide : 3 ≠ 0),sub_zero,sub_nonneg] at h1 h2
  exact ⟨h1,h2⟩

def scale : ℕ := 10^70
def val (n : ℕ) : ℝ := (n : ℝ) / scale
def twice (n : ℕ) := (2*n*scale^2)/(scale^2-n^2)
lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]
lemma doubling {n : ℕ} (hn : n < scale) :
    arctan (val (twice n)) ≤ 2*arctan (val n) ∧
      2*arctan (val n) ≤ arctan (val (twice n + 1)) := by
  have hs := scale_pos
  have h : n^2 < scale^2 := Nat.pow_lt_pow_left hn (by decide)
  have hh : (n:ℝ)^2 < (scale:ℝ)^2 := by exact_mod_cast h
  have h1 : val n*val n < 1 := by
    unfold val
    field_simp
    exact hh
  have hm := Nat.sub_pos_of_lt h
  have hm' := sub_pos.mpr hh
  have hd : 0 < 1-val n*val n := sub_pos.mpr h1
  rw [two_mul,arctan_add h1, arctan_strictMono.le_iff_le,arctan_strictMono.le_iff_le]
  have ht : (val n+val n)/(1-val n*val n) = 2*n*scale/((scale:ℝ)^2-(n:ℝ)^2) := by
    unfold val at *
    field_simp
    ring
  rw [ht]
  have lo : (twice n : ℝ)*((scale:ℝ)^2-(n:ℝ)^2) ≤ 2*n*scale^2 := by
    have hh' : (↑(twice n * (scale^2-n^2)) : ℝ) ≤ ↑(2*n*scale^2 : ℕ) :=
      Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
    rw [Nat.cast_mul,Nat.cast_sub h.le] at hh'
    push_cast at hh'
    exact hh'
  have hi : 2*(n:ℝ)*scale^2 < ((twice n:ℝ)+1)*((scale:ℝ)^2-(n:ℝ)^2) := by
    have hh' : (↑(2*n*scale^2 : ℕ) : ℝ) < ↑((scale^2-n^2)*(twice n+1) : ℕ) :=
      Nat.cast_lt.mpr (Nat.lt_mul_div_succ _ hm)
    rw [Nat.cast_mul (scale^2-n^2),Nat.cast_sub h.le,mul_comm (↑(scale^2 : ℕ)-(↑(n^2 : ℕ):ℝ))] at hh'
    push_cast at hh'
    exact hh'
  unfold val
  rw [Nat.cast_add_one,div_le_div_iff₀ hs hm',div_le_div_iff₀ hm' hs]
  constructor <;> linarith only [lo,hi]

def ok (lower : Bool) (t x : ℕ) : ℕ → Bool
  | 0 => if lower then decide (x ≤ t) else decide (t ≤ x)
  | k+1 => decide (x < scale) && ok lower t (twice x + lower.toNat) k

lemma checked {t x k : ℕ} :
    (ok true t x k = true → (2:ℝ)^k * arctan (val x) ≤ arctan (val t)) ∧
    (ok false t x k = true → arctan (val t) ≤ (2:ℝ)^k * arctan (val x)) := by
  induction k generalizing x with
  | zero =>
    simp only [ok, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq, pow_zero, one_mul,
      arctan_strictMono.le_iff_le]
    have h : Monotone val := fun i j hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) scale_pos.le
    exact ⟨fun hx => h hx,fun hx => h hx⟩
  | succ k ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,
      add_zero,pow_succ,mul_assoc]
    constructor
    · rintro ⟨hx,ht⟩
      exact (mul_le_mul_of_nonneg_left (doubling hx).2 (by positivity)).trans (ih.1 ht)
    · rintro ⟨hx,ht⟩
      exact (ih.2 ht).trans (mul_le_mul_of_nonneg_left (doubling hx).1 (by positivity))

lemma atan_lower {t i : ℕ} {x : ℝ} (h : ok true t i 60 = true) (ht : val t ≤ x) :
    (2:ℝ)^60*(val i - val i^3) ≤ arctan x := by
  have hi : 0 ≤ val i := by unfold val; positivity
  exact (mul_le_mul_of_nonneg_left (small_atan hi).1 (by positivity : (0:ℝ) ≤ 2^60)).trans
    ((checked.1 h).trans (arctan_strictMono.monotone ht))

lemma atan_upper {t i : ℕ} {x : ℝ} (h : ok false t i 60 = true) (ht : x ≤ val t) :
    arctan x ≤ (2:ℝ)^60*val i := by
  have hi : 0 ≤ val i := by unfold val; positivity
  exact ((arctan_strictMono.monotone ht).trans (checked.2 h)).trans
    (mul_le_mul_of_nonneg_left (small_atan hi).2 (by positivity))

def kl : ℝ := 12247448713915890490986420373529456959829737403283 / 10^49
def ku : ℝ := 12247448713915890490986420373529456959829737403284 / 10^49

lemma K_bounds : kl ≤ K 1 ∧ K 1 ≤ ku := by
  have hp := Kpos (by norm_num : (0:ℝ)<1)
  have h := Ksq (by norm_num : (0:ℝ)<1)
  constructor
  · apply (sq_le_sq₀ (by unfold kl; positivity) hp.le).mp
    rw [h]
    norm_num [kl,b,A]
  · apply (sq_le_sq₀ hp.le (by unfold ku; positivity)).mp
    rw [h]
    norm_num [ku,b,A]

lemma diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    arctan x-arctan y = arctan ((x-y)/(1+x*y)) := by
  rw [sub_eq_add_neg,← arctan_neg,arctan_add (by rw [mul_neg];linarith [mul_nonneg hx hy])]
  rw [mul_neg,sub_neg_eq_add,sub_eq_add_neg]

lemma F_eq {z v : ℝ} (hz : 0 ≤ z) (hv : z ≤ v) :
    F 1 z v = K 1 * arctan (K 1*(v-z)/(3/2+v*z))-arctan (2*v/(1+z*(2*v+z))) := by
  have hk := Kpos (by norm_num : (0:ℝ)<1)
  have hv' := hz.trans hv
  have hk' : K 1 ^ 2 = 3/2 := by rw [Ksq zero_lt_one];norm_num [b,A]
  have he : (v/K 1-z/K 1)/(1+v/K 1*(z/K 1)) = K 1*(v-z)/(3/2+v*z) := by
    rw [← hk']
    field_simp
  unfold F angle
  rw [diff (div_nonneg hv' hk.le) (div_nonneg hz hk.le),he,add_comm,add_sub_assoc,
    ← neg_sub (arctan (2*v+z)),diff (by positivity) hz,add_sub_cancel_right,mul_comm (2*v+z) z,
    ← sub_eq_add_neg]

lemma neg {z v : ℝ} (hz : 0 ≤ z) (hv : z ≤ v) (t i u j : ℕ)
    (h : ok false t i 60 = true) (g : ok true u j 60 = true)
    (ht : ku*(v-z)/(3/2+v*z) ≤ val t) (hu : val u ≤ 2*v/(1+z*(2*v+z)))
    (hc : ku*val i < val j - val j^3) : F 1 z v < 0 := by
  have hp := hz.trans hv
  have hq : 0 ≤ v-z := sub_nonneg.mpr hv
  have hk := Kpos (by norm_num : (0:ℝ)<1)
  have hl : 0 ≤ arctan (K 1*(v-z)/(3/2+v*z)) := arctan_nonneg.mpr (by positivity)
  have ht' : K 1*(v-z)/(3/2+v*z) ≤ val t := le_trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right K_bounds.2 hq) (by positivity)) ht
  rw [F_eq hz hv,sub_neg]
  refine lt_of_le_of_lt (mul_le_mul K_bounds.2 (atan_upper h ht') hl
    (by unfold ku; positivity)) ?_
  rw [mul_left_comm ku]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hc (by positivity)) (atan_lower g hu)

lemma pos {z v : ℝ} (hz : 0 ≤ z) (hv : z ≤ v) (t i u j : ℕ)
    (h : ok true t i 60 = true) (g : ok false u j 60 = true)
    (ht : val t ≤ kl*(v-z)/(3/2+v*z)) (hu : 2*v/(1+z*(2*v+z)) ≤ val u)
    (hc : val j < kl*(val i - val i^3)) : 0 < F 1 z v := by
  have hp := hz.trans hv
  have hq : 0 ≤ v-z := sub_nonneg.mpr hv
  have hk := Kpos (by norm_num : (0:ℝ)<1)
  have hl : 0 ≤ arctan (K 1*(v-z)/(3/2+v*z)) := arctan_nonneg.mpr (by positivity)
  have ht' : val t ≤ K 1*(v-z)/(3/2+v*z) := le_trans ht
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right K_bounds.1 hq) (by positivity))
  rw [F_eq hz hv,sub_pos]
  apply lt_of_le_of_lt (atan_upper g hu)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hc (by positivity))
  rw [mul_left_comm _ kl]
  exact le_trans (mul_le_mul_of_nonneg_left (atan_lower h ht') (by unfold kl; positivity))
    (mul_le_mul_of_nonneg_right K_bounds.1 hl)

end PL01.Numeric
