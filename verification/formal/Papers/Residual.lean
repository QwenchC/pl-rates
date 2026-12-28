import Papers.Charge
/-! Resolve a transverse vector b into an announced part and a hidden orthogonal
residual. The latter has prescribed squared length r. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}


def remain (b v : E) (r : ℝ) :=
  if r=‖b‖^2 then b else (r/‖b‖^2) • b+√(r-r^2/‖b‖^2) • v

def announce (b v c : E) := if b=c then v else ray (b-c)

lemma remain_meas {b v : A → E} {r : A → ℝ} (hb : Measurable b) (hv : Measurable v)
    (hr : Measurable r) : Measurable (fun x => remain (b x) (v x) (r x)) := by
  unfold remain
  exact Measurable.ite (measurableSet_eq_fun hr (hb.norm.pow_const 2)) hb (by fun_prop)

lemma announce_meas {b v c : A → E} (hb : Measurable b) (hv : Measurable v)
    (hc : Measurable c) : Measurable (fun x => announce (b x) (v x) (c x)) :=
  Measurable.ite (measurableSet_eq_fun hb hc) hv (ray_meas.comp (hb.sub hc))

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma ray_mem (hx : x ∈ K) : ray x ∈ K := K.smul_mem _ hx

lemma remain_geometry (hv : ‖v‖=1) (ho : ⟪v,b⟫=0) (hr : 0<r) (hr' : r≤‖b‖^2) :
    ‖remain b v r‖^2=r ∧ ⟪remain b v r,b⟫=r := by
  have hm : 0 < ‖b‖^2 := hr.trans_le hr'
  have hs : 0≤r-r^2/‖b‖^2 :=
    sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by nlinarith))
  unfold remain
  split
  next h => rw [real_inner_self_eq_norm_sq,h];exact ⟨rfl,rfl⟩
  next =>
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,ho,
      norm_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs,
      sq_sqrt hs,inner_add_left,real_inner_smul_left,real_inner_smul_left,ho,
      real_inner_self_eq_norm_sq]
    have hb : ‖b‖≠0 := by intro h;rw [h] at hm;norm_num at hm
    constructor <;> field_simp <;> ring

lemma remain_mem (hb : b ∈ K) (hv : v ∈ K) (r : ℝ) : remain b v r ∈ K := by
  unfold remain
  split
  · exact hb
  exact K.add_mem (K.smul_mem _ hb) (K.smul_mem _ hv)

lemma announce_ok (hb : b ∈ K) (hv : v ∈ K) (hv' : ‖v‖=1) (ho : ⟪v,b⟫=0)
    (hr : 0<r) (hr' : r≤‖b‖^2) :
    let c := remain b v r
    let m := announce b v c
    m ∈ K ∧ ‖m‖=1 ∧ c ∈ trim K m ∧ b-c ∈ (trim K m)ᗮ := by
  let c := remain b v r
  have hc := remain_mem hb hv r
  have bits := remain_geometry hv' ho hr hr'
  change ‖c‖^2=r ∧ ⟪c,b⟫=r at bits
  change c ∈ K at hc
  dsimp only
  change announce b v c ∈ K ∧ ‖announce b v c‖=1 ∧ c ∈ trim K (announce b v c) ∧
    b-c ∈ (trim K (announce b v c))ᗮ
  by_cases h : b=c
  · rw [announce,ite_eq_left h,← h,sub_self]
    exact ⟨hv,hv',mem_trim.mpr ⟨hb,by rw [real_inner_comm,ho]⟩,zero_mem _⟩
  rw [announce,ite_eq_right h]
  refine ⟨ray_mem (K.sub_mem hb hc),ray_unit (sub_ne_zero.mpr h),mem_trim.mpr ⟨hc,?_⟩,?_⟩
  · rw [ray,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,bits.1,bits.2,
      sub_self,mul_zero]
  simpa only [ray_restore] using
    (trim K (ray (b-c)))ᗮ.smul_mem ‖b-c‖ (axis_excluded K (ray (b-c)))

end

end PL01.Family.Relative.OneQuery.Haar.Many
