import Papers.NerineData
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

lemma grow (m : Model q.D F) (g : Ready q) (x : E) {c a : ℝ} (hc : 0 ≤ c)
    (h₁ : c-1 ≤ a) (h₂ : 1 ≤ a) :
    ‖negGrad F (x+c • negGrad F x)‖ ≤ a*‖negGrad F x‖ := by
  let A := negGrad F x
  let B := negGrad F (x+c • A)
  have hw : ‖B-A‖^2 ≤ ⟪A-B,x+c • A-x⟫ := m.coco g.hp _ _
  rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real] at hw
  have h : ‖B+((c-2)/2) • A‖ ≤ c/2*‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [hw]
  have hz := norm_sub_le (B+((c-2)/2) • A) (((c-2)/2) • A)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hz
  have he : |(c-2)/2| ≤ a-c/2 := by rw [abs_le]; constructor <;> linarith
  change ‖B‖ ≤ a*‖A‖
  linarith only [h,hz,mul_le_mul_of_nonneg_right he (norm_nonneg A)]

lemma along (m : Model q.D F) (g : Ready q) {d : ℝ} (hd : d ∈ Icc 0 1)
    (ha : negGrad F 0=A) :
    ‖negGrad F ((1+d) • A)‖ ≤ ‖A‖ ∧
    F.f 0-2.5*‖A‖^2 ≤ credit F ((1+d) • A) := by
  have hh := grow m g 0 (c:=1+d) (a:=1) (by linarith only [hd.1])
    (by linarith only [hd.2]) le_rfl
  rw [ha,zero_add,one_mul] at hh
  have h := m.1 0 ((1+d) • A)
  rw [sub_zero,show F.g 0= -A by rw [←ha,negGrad,neg_neg],inner_neg_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  refine ⟨hh,?_⟩
  rw [credit,real_inner_self_eq_norm_sq]
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) hh 2,
    mul_le_mul_of_nonneg_right hd.2 (sq_nonneg ‖A‖)]

lemma next_bound (m : Model q.D F) (g : Ready q) {y : E} {i c b r : ℝ}
    (hy : negGrad F (i • A)=y) (hb : b ∈ Icc 2 2.5) (hc : 0 ≤ c-i)
    (hr : c-i ≤ r) :
    ‖negGrad F (c • A+b • y)‖ ≤ 1.5*‖y‖+r*‖A‖ := by
  have hv := grow m g (i • A) (c:=b) (a:=1.5) (by linarith only [hb.1])
    (by linarith only [hb.2]) (by norm_num)
  rw [hy] at hv
  have hw := ng_lip F (c • A+b • y) (i • A+b • y)
  rw [add_sub_add_right_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at hw
  have hz := norm_sub_le_norm_sub_add_norm_sub (negGrad F (c • A+b • y)) (negGrad F (i • A+b • y)) 0
  rw [sub_zero,sub_zero] at hz
  linarith only [hw,hv,hz,mul_le_mul_of_nonneg_right hr (norm_nonneg A)]

lemma move (m : Model q.D F) (g : Ready q) (x y : E) :
    fee F x y ≤ ‖x-y‖^2/4 ∧
      ‖x+negGrad F x-(y+negGrad F y)‖ ≤ ‖x-y‖ := by
  have hi := m.fees g.hp y x
  have hz := sq_nonneg ‖(x-y)+(2:ℝ) • (negGrad F x-negGrad F y)‖
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    real_inner_smul_right] at hz
  have he : fee F x y+fee F y x =
      -⟪x-y,negGrad F x-negGrad F y⟫-‖negGrad F x-negGrad F y‖^2 := by
    rw [real_inner_comm (negGrad F x-negGrad F y) (x-y),←real_inner_self_eq_norm_sq]
    simp only [fee,inner_sub_left,inner_add_right,inner_sub_right]
    ring
  constructor
  · linarith only [hi,he,hz]
  · rw [add_sub_add_comm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real]
    linarith only [hi,he,m.fees g.hp x y,sq_nonneg ‖negGrad F x-negGrad F y‖]

lemma gap_at_probe {Y : E} (m : Model q.D F) (g : Ready q) (ht : negGrad F (q.siteT A)=B+P)
    (hb : negGrad F (q.siteB A)=B) :
    fee F Y (q.siteB A)-extra q F A ≤
      ‖Y-q.siteT A‖^2/4+‖P‖*‖Y-q.siteT A‖ := by
  let v := Y+negGrad F Y-(q.siteT A+negGrad F (q.siteT A))
  have h : fee F Y (q.siteB A)-extra q F A =
      fee F Y (q.siteT A)-⟪P,v⟫ := by
    simp only [v,extra,fee,ht,hb,inner_add_left,inner_sub_right]
    ring
  have w := move m g Y (q.siteT A)
  have he := (neg_le_abs ⟪P,v⟫).trans (abs_real_inner_le_norm P v)
  rw [h]
  rw [sub_eq_add_neg]
  exact add_le_add w.1 (he.trans (mul_le_mul_of_nonneg_left w.2 (norm_nonneg _)))

end PL01.Family.Coin.Seeds.Interval
