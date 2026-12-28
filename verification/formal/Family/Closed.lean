import Family.Ultra
/-! A limit objective on the Hilbert completion with the same global constants. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

variable {A : ℕ → Model.{u} p ℓ}

def f (x : Space A) := (Completion.extension (rootVal (A:=A)) x)^2/2
def g : Space A → Space A := Completion.extension (fun x : Vec A => (grad x : Space A))

lemma fc : Continuous (f (A:=A)) :=
  (Completion.continuous_extension.pow 2).div_const 2
lemma gc : Continuous (g (A:=A)) := Completion.continuous_extension

lemma fcoe (x : Vec A) : f (x : Space A)=(rootVal x)^2/2 := by
  rw [f,Completion.extension_coe (root_uniform A)]

lemma gcoe (x : Vec A) : g (x : Space A)=(grad x : Space A) :=
  Completion.extension_coe (grad_uniform A) x

lemma limit_lip (x y : Space A) : ‖g x-g y‖ ≤ ‖x-y‖ := by
  refine Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le ((gc.comp continuous_fst).sub (gc.comp continuous_snd)).norm
      (continuous_fst.sub continuous_snd).norm
  intro x y
  rw [gcoe,gcoe,← Completion.coe_sub,← Completion.coe_sub,Completion.norm_coe,Completion.norm_coe]
  exact le_of_tendsto_of_tendsto (tnorm (grad x-grad y)) (tnorm (x-y))
    (Eventually.of_forall (fun i => (A i).F.lip (x i) (y i)))

lemma limit_lower (x y : Space A) :
    f x+⟪g x,y-x⟫+ℓ/2*‖y-x‖^2 ≤ f y := by
  refine Completion.induction_on₂ x y ?_ ?_
  · have hx := fc (A:=A)
    have hg := gc (A:=A)
    apply isClosed_le <;> fun_prop
  intro x y
  rw [gcoe,← Completion.coe_sub,Completion.inner_coe,Completion.norm_coe,fcoe,fcoe]
  exact le_of_tendsto_of_tendsto
    (((tfunc x).add (tinner (grad x) (y-x))).add (((tnorm (y-x)).pow 2).const_mul (ℓ/2)))
    (tfunc y) (Eventually.of_forall (fun i => (A i).lower (x i) (y i)))

lemma limit_PL (x : Space A) : 2*p*f x ≤ ‖g x‖^2 := by
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_le (continuous_const.mul fc) (gc.norm.pow 2)
  intro x
  rw [gcoe,Completion.norm_coe,fcoe]
  exact le_of_tendsto_of_tendsto ((tfunc x).const_mul (2*p)) ((tnorm (grad x)).pow 2)
    (Eventually.of_forall (fun i => (A i).pl (x i)))

lemma limit_gradient (x : Space A) : HasGradientAt f (g x) x := by
  apply grad_of_lower (c:=|ℓ|/2) (by positivity) zero_lt_one _ _ x
  · simpa using (limit_lip (A:=A))
  intro y h
  have hh := limit_lower y (y+h)
  rw [add_sub_cancel_left] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (neg_le_abs ℓ) (sq_nonneg ‖h‖)]

def limit (A : ℕ → Model.{u} p ℓ) : Model.{u} p ℓ where
  V := Space A
  F := ⟨f,g,limit_gradient,limit_lip⟩
  start := by
    change f (0 : Space A) = 1
    rw [← Completion.coe_zero,fcoe]
    exact tendsto_nhds_unique (tfunc (0:Vec A))
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => (A i).start.symm)))
  nn _ := div_nonneg (sq_nonneg _) zero_le_two
  pl := limit_PL
  lower := limit_lower

/-- A finite expression in gradients, affine combinations and the normalized initial point. -/
inductive Point where
  | start
  | add (v w : Point)
  | smul (a : ℝ) (v : Point)
  | grad (v : Point)

namespace Point
def run (D : Model.{u} p ℓ) : Point → D.V
  | start => 0
  | add v w => run D v + run D w
  | smul a v => a • run D v
  | grad v => D.F.g (run D v)

def row (A : ℕ → Model.{u} p ℓ) : Point → Vec A
  | start => 0
  | add v w => row A v + row A w
  | smul a v => a • row A v
  | grad v => Ultra.grad (row A v)

lemma row_eq (v : Point) (i : ℕ) : v.row A i=v.run (A i) := by
  induction v with
  | start => rfl
  | add v w hv hw =>
    change v.row A i+w.row A i=v.run (A i)+w.run (A i)
    rw [hv,hw]
  | smul a v hv =>
    change a • v.row A i=a • v.run (A i)
    rw [hv]
  | grad v hv =>
    change (A i).F.g (v.row A i)=(A i).F.g (v.run (A i))
    rw [hv]

lemma row_limit (v : Point) : v.run (limit A)=(v.row A : Space A) := by
  induction v with
  | start => exact Completion.coe_zero.symm
  | add v w hv hw =>
    rw [run,hv,hw,row,Completion.coe_add]
    rfl
  | smul a v hv =>
    rw [run,hv,row,Completion.coe_smul]
    rfl
  | grad v hv =>
    rw [run,hv]
    exact gcoe (v.row A)

def val (v : Point) (D : Model.{u} p ℓ) := D.F.f (v.run D)
def innerVal (v w : Point) (D : Model.{u} p ℓ) := ⟪v.run D,w.run D⟫

lemma val_tendsto (v : Point) (A : ℕ → Model.{u} p ℓ) :
    Tendsto (fun i => v.val (A i)) along (𝓝 (v.val (limit A))) := by
  unfold val
  rw [row_limit]
  change _ ≤ 𝓝 (f (v.row A : Space A))
  rw [fcoe]
  exact (tfunc (v.row A)).congr' (Eventually.of_forall (fun i => by rw [row_eq]))

lemma inner_tendsto (v w : Point) (A : ℕ → Model.{u} p ℓ) :
    Tendsto (fun i => v.innerVal w (A i)) along (𝓝 (v.innerVal w (limit A))) := by
  unfold innerVal
  rw [row_limit,row_limit]
  change _ ≤ 𝓝 ⟪(v.row A : Space A),(w.row A : Space A)⟫
  rw [Completion.inner_coe]
  exact (tinner (v.row A) (w.row A)).congr' (Eventually.of_forall (fun i => by rw [row_eq,row_eq]))
end Point

#print axioms Point.val_tendsto
end PL01.Family.Ultra
