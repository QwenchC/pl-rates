import Papers.AsterPull
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}

abbrev Vec := Fin 3 → ℝ
def prod (W : ℝ → Vec) (Ω : ℝ → ℝ) (i j : Fin 3) (x : ℝ) := W x i*W x j/Ω x
def step (W : ℝ → Vec) (Ω : ℝ → ℝ) (i : Fin 3) (x : ℝ) := W x i/Ω x
def energy (W : ℝ → Vec) (i : Fin 3) (x : ℝ) := 2*x*W x i
def area (s r : ℝ) (f : ℝ → ℝ) := ∫ x in s..r,f x

structure Sheet (s r : ℝ) (W : ℝ → Vec) (Ω : ℝ → ℝ) : Prop where
  sorted : s≤r
  cw : ∀ i,ContinuousOn (fun t => W t i) (Icc s r)
  co : ContinuousOn Ω (Icc s r)
  mw : ∀ i,MonotoneOn (fun t => W t i) (Icc s r)
  po : ∀ t∈Icc s r,0<Ω t

structure Roll (s r : ℝ) (U : Vec) (W : ℝ → Vec) (Ω : ℝ → ℝ) : Prop
    extends Sheet s r W Ω where
  pos : 0<r
  start : 0≤ s
  initial : ∀ i,0≤W s i
  full : ∀ i,W r i≤U i
namespace Sheet
variable (H : Sheet s r W Ω)
include H

lemma product (i j : Fin 3) : ContinuousOn (prod W Ω i j) (Icc s r) :=
  ((H.cw i).mul (H.cw j)).div H.co (fun _ ht => (H.po _ ht).ne')
lemma rate (i : Fin 3) : ContinuousOn (step W Ω i) (Icc s r) :=
  (H.cw i).div H.co (fun _ ht => (H.po _ ht).ne')
lemma work (i : Fin 3) : ContinuousOn (energy W i) (Icc s r) :=
  (continuousOn_const.mul (continuousOn_id' _)).mul (H.cw i)
end Sheet
namespace Roll
variable (F : Roll s r U W Ω)
include F

lemma bounds : s/r∈Icc (0:ℝ) 1 :=
  ⟨div_nonneg F.start F.pos.le,(div_le_one F.pos).mpr F.sorted⟩
lemma ramp (i : Fin 3) : Ramp (s/r) (U i) (fun t => W (r*t) i) := by
  refine ⟨F.bounds,(F.cw i).comp (continuous_const.mul continuous_id').continuousOn
    (fun _ ht => clock_le F.pos ht),?_,?_,?_⟩
  · intro x hx y hy h
    exact F.mw i (clock_le F.pos hx) (clock_le F.pos hy) (mul_le_mul_of_nonneg_left h F.pos.le)
  · rw [mul_div_cancel₀ _ F.pos.ne']
    exact F.initial _
  rw [mul_one]
  exact F.full _

lemma value (i : Fin 3) (ht : t∈Ioc (s/r) 1) :
    (F.ramp i).make.density t=W (r*t) i := (F.ramp i).value ht
lemma bound (i : Fin 3) (ht : t∈Icc s r) : 0≤W t i :=
  (F.initial i).trans (F.mw i ⟨le_rfl,F.sorted⟩ ht ht.1)
end Roll

def speed (s r : ℝ) (Ω : ℝ → ℝ) (t : ℝ) := if s/r< t then Ω (r*t)/r else 0
lemma speed_right (Ω : ℝ → ℝ) (ht : s/r< t) : speed s r Ω t=Ω (r*t)/r := ite_eq_left ht
lemma speed_left (Ω : ℝ → ℝ) (ht : t≤ s/r) : speed s r Ω t=0 := ite_eq_right (not_lt.mpr ht)

end PL01.Family.TwoQuery.Pattern
