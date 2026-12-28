import Family.PGPlateau
import Family.Growth
/-! Nonuniqueness really changes the one-step supremum for a convex smooth term. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Plateau
variable (K : Plateau)
def start : R2 := !₂[1-K.p/(1-K.β),K.U]
def finish : R2 := !₂[1,0]

lemma first_neg : 1-K.p/(1-K.β)<0 := by
  have h := sub_pos.mpr K.ha
  rw [sub_neg,lt_div_iff₀ h]
  linarith [K.hp,K.hb]

lemma forward : K.prob.f.g K.start=K.β • (K.start-finish) := by
  ext i
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  fin_cases i
  · change 1-K.p/(1-K.β)+K.p-1=K.β*(1-K.p/(1-K.β)-1)
    have := sub_pos.mpr K.ha
    field_simp
    ring
  · change K.p*K.s=K.β*(K.U-0)
    rw [sub_zero,K.balance]

lemma end_e : K.e 1 0=K.s := by simp [e,q,max_eq_left K.sp.le]

theorem update : K.prob.Update K.β K.start finish := by
  have hx : K.start ∈ K.domain := ⟨K.first_neg.le.trans zero_le_one,le_rfl⟩
  have hy : finish ∈ K.domain := ⟨le_rfl,K.up.le⟩
  apply Split.Update.of_sub K.hb.le hx hy
  have he : K.slope finish=0 := by
    ext i
    fin_cases i
    · change K.ds 1 0=0
      simp [ds]
    · change K.du 1 0=0
      simp [du,K.end_e]
  rw [K.forward,sub_self,← he]
  exact K.support hy

lemma bad : ¬K.prob.Unique := by
  intro h
  have h1 := K.zero K.up.le
  have h2 := K.zero (le_refl K.U)
  have he := h _ h1.1 h1.2 _ h2.1 h2.2
  have he' : (0:ℝ)=K.U := congrArg (fun x : R2 => x 1) he
  exact K.up.ne he'

lemma positive : 0 < K.prob.F K.start := by
  rw [K.formula]
  change 0 < K.total (1-K.p/(1-K.β)) K.U
  unfold total
  have := K.pos
  exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero K.first_neg.ne) (sq_nonneg _))

theorem ratio : K.prob.F finish=(1+K.s^2)*((1-K.β)/(K.p-(1-K.β)))^2*K.prob.F K.start := by
  rw [K.formula,K.formula]
  change K.total 1 0=_*K.total (1-K.p/(1-K.β)) K.U
  unfold total
  rw [K.end_e,K.flat K.first_neg.le le_rfl]
  have := sub_pos.mpr K.ha
  have hh : 0 < K.p-(1-K.β) := by linarith [K.hb,K.hp]
  field_simp
  ring

lemma strict :
    ((1-K.β)/(K.p-(1-K.β)))^2*K.prob.F K.start < K.prob.F finish := by
  rw [K.ratio]
  have := sub_pos.mpr K.ha
  have hh : 0 < K.p-(1-K.β) := by linarith [K.hb,K.hp]
  have h := mul_pos (mul_pos (pow_pos K.sp 2)
    (pow_pos (div_pos this hh) 2)) K.positive
  linarith only [h]

end Plateau

theorem plateau_exists {p β : ℝ} (hp : 1 < p) (hb : 0 < β) (ha : β < 1) :
    ∃ A : Split R2, A.Data p 0 ∧ ¬A.Unique ∧
      ∃ x y, A.Update β x y ∧ 0 < A.F x ∧
      A.F y=(1+(p-1)/(2*p)*(β/(p+β))^2)*((1-β)/(p-(1-β)))^2*A.F x ∧
      ((1-β)/(p-(1-β)))^2*A.F x < A.F y := by
  have hp' := zero_lt_one.trans hp
  let d := √((p-1)/(2*p))
  have hh := div_pos (sub_pos.mpr hp) (show 0 < 2*p by positivity)
  have he : d^2=(p-1)/(2*p) := Real.sq_sqrt hh.le
  have hq : 2*p*d^2 ≤ p-1 := by rw [he,mul_div_cancel₀ _ (by positivity)]
  let K : Plateau := ⟨p,β,d,hp,hb,ha,Real.sqrt_pos.mpr hh,hq⟩
  refine ⟨K.prob,K.data,K.bad,K.start,Plateau.finish,K.update,K.positive,?_,K.strict⟩
  have he' : K.s^2=(p-1)/(2*p)*(β/(p+β))^2 := by
    change (d*β/(p+β))^2=_
    rw [mul_div_assoc,mul_pow,he]
  rw [K.ratio,he']

theorem plateau_rational :
    ∃ A : Split R2, A.Data 2 0 ∧ ¬A.Unique ∧ A.Update (1/2) !₂[-3,2/5] !₂[1,0] ∧
      A.F !₂[-3,2/5]=9 ∧ A.F !₂[1,0]=101/100 := by
  let K : Plateau := ⟨2,1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  refine ⟨K.prob,K.data,K.bad,?_,?_,?_⟩
  · have hx : K.start = !₂[-3,2/5] := by
      ext i
      fin_cases i
      · change 1-K.p/(1-K.β)=(-3:ℝ)
        norm_num [K]
      · change K.U=2/5
        norm_num [K,Plateau.U,Plateau.s]
    rw [← hx]
    exact K.update
  · rw [K.formula]
    change K.total (-3) (2/5)=9
    norm_num [Plateau.total,Plateau.e,Plateau.q,Plateau.s,K]
  · rw [K.formula]
    change K.total 1 0=101/100
    norm_num [Plateau.total,K.end_e,Plateau.s,K]

#print axioms plateau_exists
#print axioms plateau_rational
end PL01.Family.PG
