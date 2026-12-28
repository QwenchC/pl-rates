import Papers.AdaptiveLower
/-! From frame averages for a deterministic branch to the minimax value for
any randomized adaptive tree. -/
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


theorem random_lower (H : Valid p ℓ) (he : 0≤e) (he' : e≤1) (he0 : e≤h) (hw : one=true → e=1)
    (hg : ‖g‖^2=2) (hn : need one n (finrank ℝ E)) :
    credit one e n (finrank ℝ E) ≤ minimax E n p ℓ h := by
  apply below
  rintro r ⟨hr,A,m,μ,P,_,hc⟩
  let f := fun a T => frameRisk one e g P a (init g) T
  have hf : Measurable (Function.uncurry f) :=
    frame_joint one e g P measurable_snd measurable_fst measurable_const
  have h₁ (a : A) : ENNReal.ofReal (credit one e n (finrank ℝ E)) ≤
      ∫⁻ T,f a T ∂avg E := integrated he he' hw P a hg hn
  have h₂ (T : Rot E) : (∫⁻ a,f a T ∂μ) ≤ ENNReal.ofReal r := by
    have h0 : (world g T).f 0=1 := by rw [world_f,map_zero,zero_add,hg];norm_num
    exact hc _ (world_ok H _ T) h0 _ _ _ (allowed one he he0 g T) _
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  have h₃ := lintegral_mono (μ:=μ) h₁
  rw [lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hf.aemeasurable] at h₃
  exact h₃.trans (by simpa only [lintegral_const,measure_univ,mul_one] using (lintegral_mono (μ:=avg E) h₂))

theorem lower_WN (H : Valid p ℓ) (he : 0≤e) (hw : one=true → cut e=1)
    (hd : 0<d) (hn : need one n d) :
    credit one (cut e) n d ≤ WN d n p ℓ e := by
  let U := EuclideanSpace.basisFun (Fin d) ℝ
  let g : Space d := √2 • U ⟨0,hd⟩
  have hg : ‖g‖^2=2 := by
    rw [show g = _ from rfl,norm_smul,U.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt (by norm_num)]
  have hd' : finrank ℝ (Space d)=d := by simp [Space]
  have h := random_lower H (cut_nonneg he) (cut_le _) (cut_self e) hw hg (n:=n) (by rwa [hd'])
  rwa [hd'] at h

lemma spread (e : ℝ) (m : ℕ) (hd : 2*m ≤ d) :
    credit false e m d = ∏ j ∈ Finset.range m,L (d-2*j) e := by
  induction m generalizing d with
  | zero => simp [credit]
  | succ m ih =>
    rw [credit,Finset.prod_range_succ',Nat.mul_zero,tsub_zero,mul_comm]
    by_cases hx : m=0
    · subst m;simp [credit]
    have hy : nextRank false d=d-2 := by
      rw [nextRank,ite_eq_right (by simp;omega)]
    rw [hy,ih (by omega)]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [show d-2-2*i=d-2*(i+1) by omega]

lemma allequal (m : ℕ) (hd : m<d) : credit true 1 m d=1-(m:ℝ)/d := by
  induction m generalizing d with
  | zero => simp [credit]
  | succ m ih =>
    have h1 : 0<d-1 := by omega
    have h2 : 1≤d := by omega
    have h3 : 0<(d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<d by omega))
    rw [credit,L_one d h2,show nextRank true d=d-1 by simp [nextRank],ih (by omega),
      Nat.cast_succ,Nat.cast_sub h2,Nat.cast_one]
    field_simp
    ring

theorem product_lower (H : Valid p ℓ) (he : 0≤e) (hd : 0<d) (hn : 2*n ≤ d) :
    ∏ j ∈ Finset.range n,L (d-2*j) (cut e) ≤ WN d n p ℓ e := by
  rw [← spread (cut e) _ hn]
  exact lower_WN H he (by simp) hd hn

end PL01.Family.Relative.OneQuery.Haar.Many
