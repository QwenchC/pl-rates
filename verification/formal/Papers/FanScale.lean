import Papers.FanData
/-! Paper IV. Self-similarity, positivity of the intercept on one period, and its
quadratic growth at every real parameter. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

variable {D β : ℝ}


structure Similar (D : ℝ) : Prop where
  pos : 0<D
  small : D<1
  event : ∀ t,M.R (-t)=M.R t
  evenC : ∀ t,M.bias (-t)=M.bias t
  rd : ∀ t,M.R (D*t)= -D*M.R t
  cd : ∀ t,M.bias (D*t)=D^2*M.bias t
  nontrivial : ∃ t,M.R t≠0
  cont : Continuous M.bias
  db : ∀ t,t≠0 → HasDerivAt M.bias ((1-p)*(k*M.U t - M.angle t*M.X t)) t
  inc : ∀ t,0<t → 0<k*M.U t-M.angle t*M.X t

namespace Similar
variable {M : Motion ℓ p K k} (S : M.Similar D)
include S

lemma zeros : M.R 0=0 ∧ M.bias 0=0 := by
  have h1 := S.rd 0
  have h2 := S.cd 0
  rw [mul_zero] at h1 h2
  have hp := S.pos
  have hq := S.small
  constructor
  · apply mul_left_cancel₀ (show 1+D≠0 by positivity)
    linarith only [h1]
  apply mul_left_cancel₀ (show 1-D^2≠0 by nlinarith)
  linarith only [h2]

lemma positive (ht : 0<t) : 0<M.bias t := by
  obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope M.bias
    (fun t => (1-p)*(k*M.U t-M.angle t*M.X t)) ht S.cont.continuousOn
    (fun t h => S.db t h.1.ne')
  rw [S.zeros.2,sub_zero,sub_zero] at hd
  rw [← (eq_div_iff ht.ne').mp hd]
  exact mul_pos (mul_pos (sub_pos.mpr M.hi) (S.inc _ hu.1)) ht

lemma zscale (n : ℤ) (t : ℝ) : M.bias (D^n*t)=(D^n)^2*M.bias t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add₀ S.pos.ne',zpow_one,mul_comm _ D,mul_assoc,S.cd,ih]
    ring
  | pred n ih =>
    apply mul_left_cancel₀ (pow_ne_zero 2 S.pos.ne')
    rw [← S.cd,← mul_assoc,zpow_sub_one₀ S.pos.ne',
      show D*(D^(-(n:ℤ))*D⁻¹)=D^(-(n:ℤ)) by have := S.pos;field_simp,ih]
    have hp := S.pos
    field_simp

lemma growth : ∃ c : ℝ,0<c ∧ ∀ t,c*t^2 ≤ M.bias t := by
  have hp := S.pos
  have hq := (one_lt_inv₀ hp).mpr S.small
  have hc : ContinuousOn (fun t => M.bias t/t^2) (Icc 1 D⁻¹) :=
    S.cont.continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero 2
      (zero_lt_one.trans_le ht.1).ne')
  obtain ⟨c,hc',hh⟩ := isCompact_Icc.exists_forall_le' hc (a:=0) (fun t ht => by
    have ht' := zero_lt_one.trans_le ht.1
    exact div_pos (S.positive ht') (by positivity))
  refine ⟨c,hc',?_⟩
  have aux (t : ℝ) (ht : 0<t) : c*t^2 ≤ M.bias t := by
    obtain ⟨n,h1,h2⟩ := exists_mem_Ico_zpow ht hq
    rw [zpow_add₀ (inv_ne_zero hp.ne'),zpow_one] at h2
    rw [inv_zpow] at h1 h2
    have hz := zpow_pos hp n
    have hi : D^n*t ∈ Icc 1 D⁻¹ := ⟨by rw [mul_comm];exact (inv_le_iff_one_le_mul₀ hz).mp h1,
      (lt_inv_mul_iff₀ hz).mp h2 |>.le⟩
    have h3 := (le_div_iff₀ (show 0<(D^n*t)^2 by positivity)).mp (hh _ hi)
    rw [S.zscale] at h3
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
    linarith only [h3]
  intro t
  rcases lt_trichotomy t 0 with h|h|h
  · simpa [S.evenC] using aux (-t) (neg_pos.mpr h)
  · simp [h,S.zeros.2]
  exact aux t h

end Similar

end Motion

end PL01.Family.PG.Fan
