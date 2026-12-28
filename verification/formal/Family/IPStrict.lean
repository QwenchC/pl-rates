import Family.IPDirect
/-! Strict reference paths for quadratic oracle data. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {ι : Type*} {a m t : ℝ} {N : ℕ} {q : ℕ → ℝ}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
variable {d : ι → Site E} {Y : ι → ℕ → E}
variable {e : ι → Site D} {Z : ι → ℕ → D}
omit [CompleteSpace E]

namespace Bend
variable {ρ k u v : ℝ}

def stroke (k u : ℝ) := u*(1-k*(1-u))

lemma stroke_nn (hk : 0 < k) (hk' : k ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ stroke k u := by
  apply mul_nonneg hu.1
  nlinarith only [hk',mul_nonneg hk.le hu.1]

lemma stroke_le (hk : 0 < k) (hu : u ∈ Icc (0:ℝ) 1) : stroke k u ≤ u := by
  unfold stroke
  linarith only [mul_nonneg (mul_nonneg hu.1 hk.le) (sub_nonneg.mpr hu.2)]

lemma stroke_lip (hk : 0 < k) (hk' : k ≤ 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    |stroke k u-stroke k v| ≤ |u-v| *(1+k) := by
  have h : 0 ≤ 1-k+k*(u+v) :=
    add_nonneg (sub_nonneg.mpr hk') (mul_nonneg hk.le (add_nonneg hu.1 hv.1))
  rw [show stroke k u-stroke k v=(u-v)*(1-k+k*(u+v)) by unfold stroke;ring,
    abs_mul,abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hu.2 hk.le,mul_le_mul_of_nonneg_left hv.2 hk.le]

lemma stroke_sq (hk : 0 < k) (hk' : k ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) :
    k*(1-u)*(stroke k u)^2 ≤ u^2-(stroke k u)^2 := by
  have h := stroke_le hk hu
  have hn := stroke_nn hk hk' hu
  have he : u-stroke k u=k*(1-u)*u := by unfold stroke;ring
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hn h 2) (mul_nonneg hk.le (sub_nonneg.mpr hu.2))
  linarith only [h1,mul_nonneg hn (sub_nonneg.mpr h),congrArg (fun z => z*u) he]

/-- Inverse-envelope curvature rho and proximal image x. -/
def data (ρ : ℝ) (x : E) : Site E :=
  ⟨(1+ρ) • x,ρ*(1+ρ)*‖x‖^2/2,ρ • x⟩

lemma base (ρ : ℝ) (x : E) : (data ρ x).y=x := by
  simp [Site.y,data,add_smul]

lemma rest (ρ : ℝ) (x : E) : (data ρ x).rest=ρ*‖x‖^2/2 := by
  simp only [Site.rest,data,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma support (ρ m : ℝ) (x y : E) :
    (data ρ x).test m y = ρ*‖y‖^2/2 - (ρ+m)/2*‖y-x‖^2 := by
  rw [Site.test,rest,base,norm_sub_sq_real]
  simp only [data,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm]
  ring

lemma lower (hρ : 0 < ρ) (hk : 0 < k) (hk' : k ≤ 1) (hu : u ∈ Icc (0:ℝ) 1)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ k*ρ) (hc'' : c ≤ ρ+m) (x y : E) :
    (data ρ y).test m (stroke k u • x) +
      c*‖y‖^2/4*(1-u) ≤ u^2*(data ρ x).rest := by
  let z := stroke k u • x
  have hh : ‖y‖^2 ≤ 2*‖z‖^2+2*‖z-y‖^2 := by
    have h := sq_nonneg ‖2 • z-y‖
    rw [two_smul,← two_smul ℝ z,norm_sub_sq_real,real_inner_smul_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [norm_sub_sq_real]
    linarith only [h]
  have h1 := mul_le_mul_of_nonneg_right (stroke_sq hk hk' hu)
    (mul_nonneg hρ.le (sq_nonneg ‖x‖))
  have h2 := mul_le_mul_of_nonneg_right hc'
    (mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg ‖z‖))
  have h3 : c*(1-u) ≤ ρ+m := by nlinarith only [mul_nonneg hc.le hu.1,hc'']
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖z-y‖)
  have h5 := mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le (sub_nonneg.mpr hu.2))
  have he : ‖z‖^2=(stroke k u)^2*‖x‖^2 := by rw [show z=stroke k u • x from rfl,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [support,rest]
  change ρ*‖z‖^2/2-(ρ+m)/2*‖z-y‖^2+_ ≤ _
  rw [he] at h2 h5 ⊢
  linarith only [h1,h2,h4,h5]

lemma threshold (ha : 0 < a) (h : a < ρ) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ a*(1+k)^2 ≤ ρ := by
  have hp := ha.trans h
  have h1 : 0 < (ρ-a)/(4*ρ) := div_pos (sub_pos.mpr h) (by positivity)
  have h2 : (ρ-a)/(4*ρ) ≤ 1 := by field_simp;linarith
  refine ⟨_,h1,h2,?_⟩
  let k := (ρ-a)/(4*ρ)
  have e : 4*ρ*k=ρ-a := by unfold k;field_simp
  have h3 : k^2 ≤ k := by nlinarith [show 0 < k from h1,show k ≤ 1 from h2]
  change a*(1+k)^2 ≤ ρ
  linarith only [e,mul_le_mul_of_nonneg_left h3 ha.le,
    mul_nonneg (show 0 ≤ 4*ρ-3*a by linarith) h1.le]

lemma reference [Fintype ι] [Nonempty ι] (ha : 0 < a) (h : a < ρ)
    (hs : 0 ≤ a+m) (y : ι → E) (hy : ∀ i, y i ≠ 0) :
    ∃ (c : ℝ) (X : ι → ℝ → E), 0 < c ∧ Walks a m (fun i => data ρ (y i)) X ∧
      Strict m c (fun i => data ρ (y i)) X := by
  have hp := ha.trans h
  obtain ⟨k,hk,hk',ha'⟩ := threshold ha h
  let b := min (k*ρ) (ρ+m)
  have hb : 0 < b := lt_min (by positivity) (by linarith)
  let X (i : ι) (u : ℝ) := stroke k u • y i
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ (fun i => ‖y i‖^2)
    Finset.univ_nonempty
  let c := b*‖y l‖^2/4
  have hc : 0 < c := by
    have h1 := norm_pos_iff.mpr (hy l)
    unfold c;positivity
  have hh : Strict m c (fun i => data ρ (y i)) X := by
    intro i u hu j
    have h1 := lower hp hk hk' hu hb (min_le_left _ _) (min_le_right _ _) (y i) (y j)
    apply le_trans _ h1
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hu.2)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hl j (Finset.mem_univ _)) hb.le) (by norm_num)
  refine ⟨c,X,hc,⟨?_,?_,?_,?_,?_⟩,hh⟩
  · intro i
    rw [rest];positivity
  · intro i
    simp [X,stroke,base]
  · intro i u hu v hv
    have hn := norm_nonneg (y i)
    have h1 : (1+k)*‖y i‖ ≤ (data ρ (y i)).radius a := by
      apply le_of_sq_le_sq _ (Site.radius_nn _ _)
      rw [Site.radius,rest,sq_sqrt (by positivity),mul_pow,le_div_iff₀ ha]
      linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖y i‖)]
    unfold X
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (stroke_lip hk hk' hu hv) hn).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · intro i u hu j
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr hu.2)))
      (hh i u hu j)
  · intro _ i j
    simp [X,stroke]
end Bend
