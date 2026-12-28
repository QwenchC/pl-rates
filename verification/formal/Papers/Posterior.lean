import Papers.MemoryUpdate
/-! A nonzero one-step residual gives an exact state invariant for the next call. -/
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

variable {one : Bool} {Z : Memory E}


lemma charge_desc (H : Sound g K Z) (hd : finrank ℝ K=k+2) (e : ℝ) (x : E) :
    chargeAt e Z x=charge k e (‖K.starProjection x‖/‖Z.2.1‖)
      ⟪ray Z.2.1,dir e K.starProjection (ray Z.2.1) x⟫ := by
  simp only [chargeAt,H.dims,hd,H.proj,Nat.add_sub_cancel]

set_option maxHeartbeats 1000000 in
theorem posterior (he : 0≤e) (he' : e≤1) (hw : one=true → e=1)
    (H : Sound g K Z) (hs : Z.2.1≠0) (hd : finrank ℝ K=k+2)
    (hr : 0<chargeAt e Z x) :
    let W := update one e Z x
    ‖W.2.1‖^2=‖Z.2.1‖^2*chargeAt e Z x ∧ ‖W.2.1‖≤e*‖x+g‖ ∧
    ∃ J : Submodule ℝ E,J≤K ∧ x ∈ Jᗮ ∧ Sound g J W ∧ finrank ℝ J=nextRank one (k+2) := by
  let a := ray Z.2.1
  let u := dir e K.starProjection a x
  let b := strip u a
  let D := trim K u
  let t := ‖K.starProjection x‖/‖Z.2.1‖
  let z := ⟪a,u⟫
  let r := chargeAt e Z x
  let v := auxiliary D.starProjection b
  let c := remain b v r
  let P := nextProj one (k+2) D.starProjection (announce b v c)
  have hb0 : ‖a‖=1 := ray_unit hs
  have ha : a ∈ K := ray_mem H.hidden
  obtain ⟨hu,hu',hx⟩ := dir_ok he he' (by omega) ha hb0 x
  have hp : x ∈ Dᗮ := projected_orthogonal hx
  have hu0 : u≠0 := by intro h;rw [show dir e K.starProjection a x=0 from h,norm_zero] at hu';norm_num at hu'
  have hf : finrank ℝ D=k+1 := by
    have hv : finrank ℝ D+1=finrank ℝ K := trim_rank hu hu0
    omega
  have hb : b ∈ D :=
    mem_trim.mpr ⟨K.sub_mem ha (K.smul_mem _ hu),orthogonal hu' _⟩
  have hm : ‖b‖^2=1-z^2 := by rw [show b=strip u a from rfl,strip_sq hu',hb0,one_pow]
  have hc : r=charge k e t z := charge_desc H hd e x
  have h1 := charge_safe k e t hm (sq_nonneg _)
  rw [← hc] at h1
  have h2 : one=true ∨ k=0 → r=‖b‖^2 := by
    rintro (ho|hk)
    · exact h1.2.2.2.1 (hw ho)
    exact h1.2.2.2.2 hk hr
  have h3 : ‖c‖^2=r ∧ ∃ J : Submodule ℝ E, J≤D ∧ finrank ℝ J=nextRank one (k+2) ∧
      P=J.starProjection ∧ c ∈ J ∧ b-c ∈ Jᗮ := shrink_step one hb hf hr h1.2.1 h2
  obtain ⟨hcs,J,hj,hj',hP,hcJ,hbc⟩ := h3
  have h4 : update one e Z x=(nextRank one (k+2),‖Z.2.1‖ • c,P) := by
    simp only [update,H.dims,hd,H.proj]
    rw [drop_eq hu hu']
  dsimp only
  rw [h4]
  have hsq : ‖‖Z.2.1‖ • c‖^2=‖Z.2.1‖^2*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_pow,hcs]
  refine ⟨hsq,?_,J,hj.trans (trim_le _ _),orthogonal_le hj hp,
    ⟨hj'.symm,J.smul_mem _ hcJ,state_known H hj hbc,hP⟩,hj'⟩
  apply le_of_sq_le_sq _ (mul_nonneg he (norm_nonneg _))
  dsimp only
  rw [hsq,mul_pow]
  have h5 : ‖K.starProjection (x+g)‖^2=‖Z.2.1‖^2*(1+t^2+2*t*z) := state_residual H hs hx
  have hy := pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (x+g)) 2
  rw [h5] at hy
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg e),
    mul_le_mul_of_nonneg_left h1.2.2.1 (sq_nonneg ‖Z.2.1‖)]

end PL01.Family.Relative.OneQuery.Haar.Many
