import PL01.Digits
/-! Direct implications from rational bounds on z and v to the true
optimal constant step, the attained factors, and both phase transitions. -/
open Set Real
noncomputable section
namespace PL01.Numeric

def value (u w : ℝ) := (3/2+u^2)/(3/2+w^2)
def test (u t v w : ℝ) := value u w * (1+(2*v+u)^2)/(1+t^2)

lemma evaluation (z : ℝ) :
    (rho 1 z)^2 = value z (root 1 z) ∧
    (2+critical 1 z)^2 = test z z (root 1 z) (root 1 z) := by
  have h : (rho 1 z)^2 = value z (root 1 z) := by
    rw [rho,ratio_sq zero_lt_one,show b 1=3/2 by norm_num [b,A]]
    rfl
  refine ⟨h,?_⟩
  rw [critical,add_sub_cancel,div_pow,mul_pow,h,Msq,Msq]
  rfl

lemma value_mono {x y u v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : 0 ≤ u) (huv : u ≤ v) :
    value x v ≤ value y u := by
  unfold value
  gcongr

lemma test_mono {x y s t u v q r : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s) (hst : s ≤ t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hq : 0 ≤ q) (hqr : q ≤ r) :
    test x t u r ≤ test y s v q := by
  unfold test
  have h : 0 ≤ value y q := by unfold value; positivity
  have hv := value_mono hx hxy hq hqr
  gcongr

variable {l z u m w : ℝ}
lemma range_at (hl : 0 ≤ l) (hm : 0 ≤ m) (hz : l ≤ z ∧ z ≤ u)
    (hb : m ≤ root 1 l) (he : root 1 u ≤ w) :
    (value l w ≤ rho 1 z^2 ∧ rho 1 z^2 ≤ value u m) ∧
    (test l u m w ≤ (2+critical 1 z)^2 ∧ (2+critical 1 z)^2 ≤ test u l w m) := by
  have hz' := hl.trans hz.1
  have hv := (root_increasing zero_lt_one).monotoneOn
  have hm' := hb.trans (hv hl hz' hz.1)
  have hw := (hv hz' (hz'.trans hz.2) hz.2).trans he
  have hp := hm.trans hm'
  rw [(evaluation z).1,(evaluation z).2]
  exact ⟨⟨value_mono hl hz.1 hp hw,value_mono hz' hz.2 hm hm'⟩,
    ⟨test_mono hl hz.1 hz' hz.2 hm hm' hp hw,test_mono hz' hz.2 hl hz.1 hp hw hm hm'⟩⟩

lemma starBracket : zBestLo ≤ starZ 1 ∧ starZ 1 ≤ zBestHi := by
  have hh := (star_spec zero_lt_one)
  have hlo : 0 ≤ zBestLo := by norm_num [zBestLo]
  have hhi : 0 ≤ zBestHi := by norm_num [zBestHi]
  have ha : direction 1 zBestLo ≤ 0 := by
    unfold direction Xcrit
    calc
      _ ≤ zBestLo*(2*zBestLoU+zBestLo)-1 := by gcongr; exact zBestLoBounds.2
      _ ≤ 0 := by norm_num [zBestLo,zBestLoU]
  have hb : 0 ≤ direction 1 zBestHi := by
    unfold direction Xcrit
    calc
      _ ≤ zBestHi*(2*zBestHiL+zBestHi)-1 := by norm_num [zBestHi,zBestHiL]
      _ ≤ _ := by gcongr; exact zBestHiBounds.1
  exact ⟨((direction_mono zero_lt_one).le_iff_le hlo hh.1.le).mp (ha.trans_eq hh.2.symm),
    ((direction_mono zero_lt_one).le_iff_le hh.1.le hhi).mp (hh.2.trans_le hb)⟩

lemma testBracket : ∃ z : ℝ, (zTestLo ≤ z ∧ z ≤ zTestHi) ∧ 1+critical 1 z=4/3 := by
  have hlo : 0 ≤ zTestLo := by norm_num [zTestLo]
  have hhi : 0 ≤ zTestHi := by norm_num [zTestHi]
  have lo := (range_at hlo (by norm_num [zTestLoL] : 0 ≤ zTestLoL) ⟨le_rfl,le_rfl⟩
    zTestLoBounds.1 zTestLoBounds.2).2.2
  have hi := (range_at hhi (by norm_num [zTestHiL] : 0 ≤ zTestHiL) ⟨le_rfl,le_rfl⟩
    zTestHiBounds.1 zTestHiBounds.2).2.1
  have hl : 2+critical 1 zTestLo ≤ 7/3 := by
    apply (sq_le_sq₀ (by linarith [critical_pos zero_lt_one hlo]) (by norm_num)).mp
    exact lo.trans (by norm_num [test,value,zTestLo,zTestLoL,zTestLoU])
  have hu : 7/3 ≤ 2+critical 1 zTestHi := by
    apply (sq_le_sq₀ (by norm_num) (by linarith [critical_pos zero_lt_one hhi])).mp
    exact le_trans (by norm_num [test,value,zTestHi,zTestHiL,zTestHiU]) hi
  have hc : ContinuousOn (critical 1) (Icc zTestLo zTestHi) :=
    (critical_cont zero_lt_one).mono (fun _ hx => hlo.trans hx.1)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num [zTestLo,zTestHi] : zTestLo ≤ zTestHi)
    hc (show 1/3 ∈ Icc (critical 1 zTestLo) (critical 1 zTestHi) from ⟨by linarith,by linarith⟩)
  exact ⟨z,hz,by linarith⟩

lemma half_ratio : (1/2:ℝ)/(1-1/2)=1 := by norm_num

theorem example_four_thirds :
    rate (1/2) (4/3) ∈ Ioo 0.18256153979902109155 0.18256153979902109156 := by
  obtain ⟨z,hz,he⟩ := testBracket
  have hl : 0 ≤ zTestLo := by norm_num [zTestLo]
  have hh := (range_at hl (by norm_num [zTestLoL] : 0 ≤ zTestLoL) hz
    zTestLoBounds.1 zTestHiBounds.2).1
  rw [rate,half_ratio,← he,factor_crit zero_lt_one (hl.trans hz.1)]
  exact ⟨lt_of_lt_of_le (by norm_num [value,zTestLo,zTestHiU]) hh.1,
    lt_of_le_of_lt hh.2 (by norm_num [value,zTestHi,zTestLoL])⟩

theorem example_best :
    bestStep (1/2) ∈ Ioo 1.32358828207848280028 1.32358828207848280029 ∧
    rate (1/2) (bestStep (1/2)) ∈ Ioo 0.18249316420343968274 0.18249316420343968275 := by
  have hr := range_at (by norm_num [zBestLo]) (by norm_num [zBestLoL]) starBracket
    zBestLoBounds.1 zBestHiBounds.2
  rw [best_rate (by norm_num : (0:ℝ)<1/2) (by norm_num),bestStep,half_ratio]
  have hk := critical_pos zero_lt_one (star_spec zero_lt_one).1.le
  have hl : 2.32358828207848280028 < 2+critical 1 (starZ 1) := by
    apply (sq_lt_sq₀ (by norm_num) (by linarith)).mp
    exact lt_of_lt_of_le (by norm_num [test,value,zBestLo,zBestHi,zBestLoL,zBestHiU]) hr.2.1
  have hu : 2+critical 1 (starZ 1) < 2.32358828207848280029 := by
    apply (sq_lt_sq₀ (by linarith) (by norm_num)).mp
    exact lt_of_le_of_lt hr.2.2 (by norm_num [test,value,zBestLo,zBestHi,zBestLoL,zBestHiU])
  exact ⟨⟨by linarith,by linarith⟩,
    ⟨lt_of_lt_of_le (by norm_num [value,zBestLo,zBestHiU]) hr.1.1,
     lt_of_le_of_lt hr.1.2 (by norm_num [value,zBestHi,zBestLoL])⟩⟩

theorem example_breaks :
    1+critical 1 0 ∈ Ioo 1.25209356446657749822 1.25209356446657749823 ∧
    1+boundary 1 ∈ Ioo 1.45742710775633810997 1.45742710775633810998 := by
  have hr := (range_at (by norm_num [zBase] : 0 ≤ zBase) (by norm_num [zBaseL] : 0 ≤ zBaseL)
    ⟨le_rfl,le_rfl⟩ zBaseBounds.1 zBaseBounds.2).2
  have hk := critical_pos zero_lt_one (le_refl (0:ℝ))
  have hl : 2.25209356446657749822 < 2+critical 1 0 := by
    apply (sq_lt_sq₀ (by norm_num) (by linarith)).mp
    exact lt_of_lt_of_le (by norm_num [test,value,zBase,zBaseL,zBaseU]) hr.1
  have hu : 2+critical 1 0 < 2.25209356446657749823 := by
    apply (sq_lt_sq₀ (by linarith) (by norm_num)).mp
    exact lt_of_le_of_lt hr.2 (by norm_num [test,value,zBase,zBaseL,zBaseU])
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  have hA := boundary_pos zero_lt_one
  have hB := boundary_eq zero_lt_one
  unfold A at hB
  constructor <;> nlinarith only [hA,hB]

#print axioms example_four_thirds
#print axioms example_best
#print axioms example_breaks
end PL01.Numeric
