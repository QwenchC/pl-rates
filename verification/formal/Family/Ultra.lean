import Family.Forced
/-! Bounded sequences of points and their Hilbert space limit. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

abbrev ultr := Ultrafilter.of (atTop : Filter ℕ)
abbrev along : Filter ℕ := ultr
lemma along_le : along ≤ atTop := Ultrafilter.of_le atTop
def value (f : ℕ → ℝ) := limUnder along f

lemma tends {f : ℕ → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) : Tendsto f along (𝓝 (value f)) := by
  have hm : (↑(ultr.map f) : Filter ℝ) ≤ 𝓟 (Icc (-C) C) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (Eventually.of_forall (fun i => abs_le.mp (h i)))
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  apply tendsto_nhds_limUnder
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

structure Model (p ℓ : ℝ) where
  V : Type u
  [group : NormedAddCommGroup V]
  [space : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  F : Smooth V
  start : F.f 0=1
  nn : ∀ v, 0 ≤ F.f v
  pl : PL F p
  lower : Strong F ℓ

attribute [instance] Model.group Model.space Model.complete

def bounded (A : ℕ → Model.{u} p ℓ) : Submodule ℝ (∀ i, (A i).V) where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C}
  zero_mem' := ⟨0,fun i => by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C+D,fun i => (norm_add_le _ _).trans (add_le_add (hC i) (hD i))⟩
  smul_mem' := by
    rintro a x ⟨C,hC⟩
    exact ⟨‖a‖*C,fun i => (norm_smul a (x i)).le.trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg a))⟩

def Vec (A : ℕ → Model.{u} p ℓ) := ↥(bounded A)
variable {A : ℕ → Model.{u} p ℓ}
instance : AddCommGroup (Vec A) := inferInstanceAs (AddCommGroup ↥(bounded A))
instance : Module ℝ (Vec A) := inferInstanceAs (Module ℝ ↥(bounded A))
instance : CoeFun (Vec A) (fun _ => ∀ i, (A i).V) := ⟨fun x => (x : ↥(bounded A)).val⟩

lemma Vec.bnd (x : Vec A) : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C := (x : ↥(bounded A)).property

def dot (x y : Vec A) := value fun i => ⟪x i,y i⟫

lemma dot_tends (x y : Vec A) :
    Tendsto (fun i => ⟪x i,y i⟫) along (𝓝 (dot x y)) := by
  obtain ⟨C,hC⟩ := x.bnd
  obtain ⟨D,hD⟩ := y.bnd
  exact tends (C:=C*D) (fun i => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hC i) (hD i) (norm_nonneg _) ((norm_nonneg _).trans (hC i))))

@[instance_reducible] def core (A : ℕ → Model.{u} p ℓ) : PreInnerProductSpace.Core ℝ (Vec A) where
  inner := dot
  conj_inner_symm x y := by
    change dot y x=dot x y
    refine tendsto_nhds_unique (dot_tends y x) ((dot_tends x y).congr' ?_)
    exact Eventually.of_forall (fun i => real_inner_comm _ _)
  re_inner_nonneg x := by
    change 0 ≤ dot x x
    apply ge_of_tendsto (dot_tends x x)
    exact Eventually.of_forall (fun i => real_inner_self_nonneg)
  add_left x y z := by
    refine tendsto_nhds_unique (dot_tends (x+y) z)
      (((dot_tends x z).add (dot_tends y z)).congr' ?_)
    exact Eventually.of_forall (fun i => (inner_add_left (x i) (y i) (z i)).symm)
  smul_left x y c := by
    change dot (c • x) y=c*dot x y
    refine tendsto_nhds_unique (dot_tends (c • x) y)
      (((dot_tends x y).const_mul c).congr' ?_)
    exact Eventually.of_forall (fun i => (real_inner_smul_left (x i) (y i) c).symm)

instance : SeminormedAddCommGroup (Vec A) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ (core A)
instance : InnerProductSpace ℝ (Vec A) := InnerProductSpace.ofCore (core A)

lemma tinner (x y : Vec A) :
    Tendsto (fun i => ⟪x i,y i⟫) along (𝓝 ⟪x,y⟫) := dot_tends x y

lemma tnorm (x : Vec A) : Tendsto (fun i => ‖x i‖) along (𝓝 ‖x‖) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using (tinner x x).sqrt

abbrev Space (A : ℕ → Model.{u} p ℓ) := Completion (Vec A)

lemma root_diff (D : Model.{u} p ℓ) (x y : D.V) :
    √(2*D.F.f x)-√(2*D.F.f y) ≤ ‖x-y‖ := by
  have hy : 0 ≤ 2*D.F.f y := mul_nonneg zero_le_two (D.nn y)
  have hd : ‖D.F.g y‖ ≤ √(2*D.F.f y) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (D.F.descent D.nn y)
  rw [sub_le_iff_le_add]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  have h := (abs_le.mp (D.F.quadratic y (x-y))).2
  rw [add_sub_cancel] at h
  have hh := ((le_abs_self _).trans (abs_real_inner_le_norm (D.F.g y) (x-y))).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  linarith only [h,hh,Real.sq_sqrt hy]

lemma root_lip (D : Model.{u} p ℓ) (x y : D.V) :
    |√(2*D.F.f x)-√(2*D.F.f y)| ≤ ‖x-y‖ := by
  have h := root_diff D y x
  rw [norm_sub_rev] at h
  exact abs_sub_le_iff.mpr ⟨root_diff D x y,h⟩

def grad (x : Vec A) : Vec A := by
  refine ⟨fun i => (A i).F.g (x i),?_⟩
  obtain ⟨C,hC⟩ := x.bnd
  refine ⟨C+2,fun i => ?_⟩
  have h := (A i).F.lip (x i) 0
  have h0 := (A i).F.descent (A i).nn 0
  rw [(A i).start] at h0
  rw [sub_zero] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans (hC i)) (by nlinarith only [h0]))

def rootVal (x : Vec A) := value fun i => √(2*(A i).F.f (x i))
lemma troot (x : Vec A) :
    Tendsto (fun i => √(2*(A i).F.f (x i))) along (𝓝 (rootVal x)) := by
  obtain ⟨C,hC⟩ := x.bnd
  apply tends (C:=C+√2)
  intro i
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := root_diff (A i) (x i) 0
  rw [sub_zero,(A i).start,mul_one] at h
  exact sub_le_iff_le_add.mp (h.trans (hC i))

lemma tfunc (x : Vec A) :
    Tendsto (fun i => (A i).F.f (x i)) along (𝓝 ((rootVal x)^2/2)) := by
  refine (((troot x).pow 2).div_const 2).congr' (Eventually.of_forall ?_)
  intro i
  rw [Real.sq_sqrt (mul_nonneg zero_le_two ((A i).nn _))]
  ring

lemma root_uniform (A : ℕ → Model.{u} p ℓ) : UniformContinuous (rootVal (A:=A)) := by
  apply LipschitzWith.uniformContinuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
  exact le_of_tendsto_of_tendsto (((troot x).sub (troot y)).abs) (tnorm (x-y))
    (Eventually.of_forall (fun i => root_lip (A i) (x i) (y i)))

lemma grad_uniform (A : ℕ → Model.{u} p ℓ) :
    UniformContinuous (fun x : Vec A => (grad x : Space A)) := by
  apply LipschitzWith.uniformContinuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← Completion.coe_sub,Completion.norm_coe]
  exact le_of_tendsto_of_tendsto (tnorm (grad x-grad y)) (tnorm (x-y))
    (Eventually.of_forall (fun i => (A i).F.lip (x i) (y i)))

end PL01.Family.Ultra
