import Papers.QuadraticPrior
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


def frameRisk (one : Bool) (e : ℝ) (g : E) (P : Tree E A n) (a : A) (Z : Memory E)
    (T : Rot E) := risk (world g T) (strategy one e g T) P a Z

lemma frame_joint (one : Bool) (e : ℝ) (g : E) (P : Tree E A n)
    {T : C → Rot E} {a : C → A} {Z : C → Memory E}
    (hT : Measurable T) (ha : Measurable a) (hZ : Measurable Z) :
    Measurable (fun i => frameRisk one e g P (a i) (Z i) (T i)) := by
  have h1 (q : C → E) (hq : Measurable q) : Measurable (fun i => (world g (T i)).f (q i)) := by
    simp only [world_f]
    exact (((meas_act hT hq).add_const g).norm.pow_const 2).div_const _
  exact ENNReal.measurable_ofReal.comp (h1 _ (play_meas (R:=fun i => strategy one e g (T i))
    h1 (fun _ h _ h' => strategy_meas one e g hT h' h) P ha hZ))

lemma frame_meas (one : Bool) (e : ℝ) (g : E) (P : Tree E A n) (a : A) (Z : Memory E) :
    Measurable (frameRisk one e g P a Z) :=
  frame_joint one e g P measurable_id measurable_const measurable_const

omit [BorelSpace E] [MeasurableSpace E] in
lemma last_support (H : Sound g K Z) (x : E) :
    ‖Z.2.1‖^2 + 2*⟪Z.2.1,x⟫ ≤ ‖x+g‖^2 := by
  have h := H.known _ H.hidden
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  have hv := sq_nonneg ‖Z.2.1-(x+g)‖
  rw [norm_sub_sq_real,inner_add_right] at hv
  linarith only [h,hv]

omit [BorelSpace E] [MeasurableSpace E] in
lemma reverse_hidden (H : Sound g K Z) : ∃ L : free K, ∀ x : E, ⟪Z.2.1,act (L:Rot E) x⟫= -⟪Z.2.1,x⟫ := by
  let S := Kᗮ.reflection
  have hs : pack S ∈ free K := by
    intro x hx
    rw [act_pack]
    exact reflection_mem_subspace_eq_self hx
  refine ⟨⟨_,hs⟩,fun x => ?_⟩
  change ⟪Z.2.1,act (pack S) x⟫=_
  have hy : S Z.2.1= -Z.2.1 := reflection_mem_subspace_orthogonalComplement_eq_neg
    (by rw [orthogonal_orthogonal];exact H.hidden)
  have he := S.inner_map_map Z.2.1 x
  rw [hy,inner_neg_left] at he
  rw [act_pack,← he,neg_neg]

theorem last_lower (H : Sound g K Z) (f : A → E) (hf : Measurable f) (a : A)
    (T : Rot E) (one : Bool) (e : ℝ) :
    ENNReal.ofReal (‖Z.2.1‖^2/2) ≤ meanFree K (frameRisk one e g (.finish f hf) a Z) T := by
  obtain ⟨L,hL⟩ := reverse_hidden H
  have hm := (frame_meas one e g (.finish f hf) a Z).comp
    ((show Measurable (fun R : free K => (R:Rot E)) from measurable_subtype_coe).mul_const T)
  rw [← add_zero (meanFree _ _ _)]
  apply average_pair hm L
  intro S
  let x := act ((S:Rot E)*T) (f a)
  have hu := last_support H (act (L:Rot E) x)
  rw [hL] at hu
  change 2*ENNReal.ofReal _ ≤ ENNReal.ofReal ((world g ((S:Rot E)*T)).f (f a))+
    ENNReal.ofReal ((world g (((L*S:free K):Rot E)*T)).f (f a))+2*0
  rw [mul_zero,add_zero,world_f,world_f,Subgroup.coe_mul,mul_assoc,act_mul (L:Rot E),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by
    change 2*(‖Z.2.1‖^2/2) ≤ ‖x+g‖^2/2+‖act (L:Rot E) x+g‖^2/2
    linarith only [hu,last_support H x])

end PL01.Family.Relative.OneQuery.Haar.Many
