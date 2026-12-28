import Papers.Posterior
/-! A rotated quadratic prior, with a deterministic response for each frame. -/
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


def bowl (g : E) : Smooth E where
  f x := (1/2:ℝ)*‖x+g‖^2
  g x := x+g
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hasFDerivAt_id x).add_const g).norm_sq.const_mul (1/2:ℝ)
    convert h using 1
    all_goals try rfl
    ext u
    simp
  lip x y := by rw [add_sub_add_right_eq_sub]

def world (g : E) (T : Rot E) := bowl ((act T).symm g)

omit [MeasurableSpace E] [BorelSpace E] in
lemma world_f (g x : E) (T : Rot E) : (world g T).f x=‖act T x+g‖^2/2 := by
  simp only [world,bowl,← (act T).norm_map (x+(act T).symm g)]
  rw [map_add,LinearIsometryEquiv.apply_symm_apply]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma world_g (g x : E) (T : Rot E) : (world g T).g x=(act T).symm (act T x+g) := by
  simp [world,bowl]

omit [MeasurableSpace E] [BorelSpace E] in
lemma world_ok (H : Valid p ℓ) (g : E) (T : Rot E) : Admissible (world g T) p ℓ := by
  let v := (act T).symm g
  refine ⟨fun x => ?_,fun x y => ?_,fun x => ?_,⟨-v,?_⟩⟩
  · change 2*p*(1/2*‖x+v‖^2) ≤ ‖x+v‖^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr H.hp') (sq_nonneg ‖x+v‖)]
  · change 1/2*‖x+v‖^2+⟪x+v,y-x⟫+ℓ/2*‖y-x‖^2 ≤ 1/2*‖y+v‖^2
    have h := norm_add_sq_real (x+v) (y-x)
    rw [show x+v+(y-x)=y+v by abel] at h
    linarith only [h,mul_nonneg (sub_nonneg.mpr (H.hl'.trans H.hp')) (sq_nonneg ‖y-x‖)]
  · rw [world_f]; positivity
  change 1/2*‖-v+v‖^2=0
  simp

def reveal (one : Bool) (e : ℝ) (g : E) (Z : Memory E) (x : E) : E :=
  let W := update one e Z x
  if ‖W.2.1‖≤e*‖x+g‖ then x+g-W.2.1 else x+g

def strategy (one : Bool) (e : ℝ) (g : E) (T : Rot E)
    (a : Memory E × E) : E × Memory E :=
  ((act T).symm (reveal one e g a.1 (act T a.2)), update one e a.1 (act T a.2))

lemma reveal_meas (one : Bool) (e : ℝ) (g : E) {Z : A → Memory E} {x : A → E}
    (hZ : Measurable Z) (hx : Measurable x) :
    Measurable (fun i => reveal one e g (Z i) (x i)) := by
  have hw := (update_meas one e hZ hx).snd.fst
  exact Measurable.ite (measurableSet_le hw.norm (measurable_const.mul (hx.add_const g).norm))
    ((hx.add_const g).sub hw) (hx.add_const g)

lemma strategy_meas (one : Bool) (e : ℝ) (g : E)
    {T : A → Rot E} {Z : A → Memory E} {x : A → E}
    (hT : Measurable T) (hZ : Measurable Z) (hx : Measurable x) :
    Measurable (fun i => strategy one e g (T i) (Z i,x i)) := by
  have hy := meas_act hT hx
  have hf := meas_act hT.inv (reveal_meas one e g hZ hy)
  simpa only [Pi.inv_apply,act_inv,strategy] using hf.prodMk (update_meas one e hZ hy)

lemma allowed (one : Bool) (he : 0≤e) (he' : e≤r) (g : E) (T : Rot E) :
    legal (world g T) r (strategy one e g T) := by
  refine ⟨strategy_meas one e g measurable_const measurable_fst measurable_snd,fun z x => ?_⟩
  rw [world_g]
  simp only [strategy,← map_sub,LinearIsometryEquiv.norm_map]
  unfold reveal
  dsimp only
  split
  next h =>
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact h.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  rw [sub_self,norm_zero]
  exact mul_nonneg (he.trans he') (norm_nonneg _)

end PL01.Family.Relative.OneQuery.Haar.Many
