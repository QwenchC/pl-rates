import Papers.ModeEnergyEq
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

def arcSet := Icc (-B.z) B.z
def flux (k t : ℝ) := k*(R ℓ B.z*B.F (-B.z))/(R ℓ t*B.F t)
def mark (t : ℝ) := stroke p ℓ B.S B.F t
def income (k t : ℝ) :=
  (B.flux k t*B.mark t-k*B.mark (-B.z))/arcE p ℓ B.S B.F 0
def lowBox (k t : ℝ) := B.flux k t*B.F t*w t/(B.v*(1-ℓ))
def flow (k : ℝ) : Action.Modes :=
  ⟨B.S,fun t => t*B.S t/B.v,fun t => t*B.F t,fun t => B.F t/B.v,
  fun t => B.flux k t/B.S t,fun t => B.S t/(B.F t*w t),
  fun t => B.F t/(B.S t*n ℓ t),B.income k,B.lowBox k⟩

lemma span : -B.z<B.z := neg_lt_self B.run.hz
lemma first_mem : -B.z∈B.arcSet := left_mem_Icc.mpr B.span.le
lemma last_mem : B.z∈B.arcSet := right_mem_Icc.mpr B.span.le
lemma f_pos (ht : t∈B.arcSet) : 0<B.F t := by
  rcases ht.1.eq_or_lt with rfl|h
  · exact B.fp
  exact (B.run.strict t ⟨h,ht.2⟩).2

lemma flux_pos (hk : 0<k) (ht : t∈B.arcSet) : 0<B.flux k t :=
  div_pos (mul_pos hk (mul_pos (Rp B.run.lt B.run.right) B.fp))
    (mul_pos (Rp B.run.lt (B.run.inside_arc ht)) (B.f_pos ht))
lemma flux_init (k : ℝ) : B.flux k (-B.z)=k := by
  rw [flux,R_even,mul_div_cancel_right₀ _ (mul_pos (Rp B.run.lt B.run.right) B.fp).ne']
lemma flux_final (k : ℝ) : B.flux k B.z*B.F B.z=k*B.F (-B.z) := by
  have := Rp B.run.lt B.run.right
  have := B.f_pos B.last_mem
  rw [flux]
  field_simp
lemma income_init (k : ℝ) : B.income k (-B.z)=0 := by
  rw [income,B.flux_init,sub_self,zero_div]
lemma same_box (k : ℝ) : B.lowBox k (-B.z)=B.lowBox k B.z := by
  rw [lowBox,lowBox,B.flux_init,B.flux_final]
  simp [w]
end Seed
end PL01.Family.PG.Transfer
