import Papers.FanScale
/-! Paper IV. The zero support cannot be active away from the origin. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

variable {D β : ℝ}

namespace Similar
variable {M : Motion ℓ p K k} (S : M.Similar D)
include S


lemma favorable (hP : P≠0) : ∃ t : ℝ, 0 < M.lift t P := by
  have hp := S.pos
  have hk := M.hk
  have hj := M.hi
  by_cases hx : P 0=0
  · have hy : P 1≠0 := by
      intro he
      apply hP
      ext i;fin_cases i
      · exact hx
      exact he
    refine ⟨P 1,?_⟩
    rw [lift,hx,mul_zero,zero_add,mul_assoc _ (P 1),← sq]
    positivity
  obtain ⟨t,ht⟩ := S.nontrivial
  have ha : ∃ s,M.R s*P 0>0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero ht hx) with h|h
    · refine ⟨D*t,?_⟩
      rw [S.rd,mul_assoc]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) h
    exact ⟨t,h⟩
  obtain ⟨s,hs⟩ := ha
  have he : M.lift s P+M.lift (-s) P=2*(M.R s*P 0) := by
    rw [lift,lift,S.event]
    ring
  by_cases h : 0<M.lift s P
  · exact ⟨s,h⟩
  exact ⟨-s,by linarith⟩

lemma even_powers (n : ℕ) (P : R2) (t : ℝ) :
    M.lift ((D^2)^n*t) P=(D^2)^n*M.lift t P ∧
    M.bias ((D^2)^n*t)=((D^2)^n)^2*M.bias t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (D^2) n,mul_comm _ (D^2),mul_assoc]
    have hf (u : ℝ) : M.lift (D^2*u) P=D^2*M.lift u P ∧
        M.bias (D^2*u)=(D^2)^2*M.bias u := by
      rw [sq D,mul_assoc D D,lift,S.rd,S.rd,S.cd,S.cd,lift]
      constructor <;> ring
    rw [(hf _).1,(hf _).2,ih.1,ih.2]
    constructor <;> ring

lemma paid (hP : P≠0) : ∃ t : ℝ, 0 < M.pen P t := by
  obtain ⟨t,ht⟩ := S.favorable hP
  have hd := S.pos
  have hh := S.small
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ D^2 by positivity)
    (show D^2<1 by nlinarith)).mul_const (M.bias t)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds ht)).exists
  refine ⟨(D^2)^n*t,?_⟩
  rw [pen,(S.even_powers _ _ _).1,(S.even_powers _ P _).2,sub_pos]
  change (D^2)^n*M.bias t<M.lift t P at hn
  linarith only [mul_lt_mul_of_pos_left hn (show 0<(D^2)^n by positivity)]

theorem law : ∃ c,M.FanLaw c := by
  obtain ⟨c,hc,h⟩ := S.growth
  exact ⟨c,hc,S.zeros.1,S.zeros.2,S.cont,h,fun _ => S.paid,S.db⟩

theorem valid : M.problem.Data p ℓ ∧ M.problem.F 0=0 ∧ M.problem.D=univ := by
  obtain ⟨_,H⟩ := S.law
  exact ⟨H.data,H.zero,rfl⟩

end Similar

end Motion

end PL01.Family.PG.Fan
