import Papers.Attain
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

/-- The two step lengths of a gradient schedule. Putting b = 0 also represents
    a single step, with the final point repeated as an interpolation sample. -/
def plan (h b : ℝ) (_i j : Fin 3) : ℝ :=
  if j=0 then h else if j=1 then b else 0

abbrev subopt (h b : ℝ) := optimum (plan h b) 1 0

omit [CompleteSpace E] in
lemma follows_iff : Matches (plan h b) d ↔
    (d 1).x=(d 0).x-h • (d 0).g ∧ (d 2).x=(d 1).x-b • (d 1).g := by
  have h₀ : Finset.Iio (0 : Fin 3)=∅ := by decide
  have h₁ : Finset.Iio (1 : Fin 3)={0} := by decide
  have h₂ : Finset.Iio (2 : Fin 3)={0,1} := by decide
  have he : Matches (plan h b) d ↔
      (d 1).x=(d 0).x-h • (d 0).g ∧ (d 2).x=(d 0).x-(h • (d 0).g+b • (d 1).g) := by
    unfold Matches
    rw [Fin.forall_fin_succ]
    simp [Fin.forall_fin_succ,h₀,h₁,h₂,plan]
  rw [he]
  exact and_congr_right fun h => by rw [h,sub_add_eq_sub_sub]

lemma master : IsGreatest (trueSet (plan h b) 1 0) (subopt h b) :=
  maximum one_pos le_rfl (by norm_num) _

lemma mesh_sq (hk : 0<k) (j : ℕ) :
    (k:ℝ)^2*nodeTime k j=(k:ℝ)^2-(j:ℝ)^2 := by
  unfold nodeTime
  field_simp

lemma mesh_step (hk : 0<k) (j : ℕ) :
    (k:ℝ)^2*(nodeTime k j-nodeTime k (j+1))=2*(j:ℝ)+1 := by
  rw [mul_sub,mesh_sq hk,mesh_sq hk]
  push_cast
  ring

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

def V.get (v : V) : Fin 3 → ℤ := ![v.x,v.y,v.z]
def V.zero : V := ⟨0,0,0⟩
def V.plus (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def V.minus (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def V.scale (c : ℤ) (u : V) : V := ⟨c*u.x,c*u.y,c*u.z⟩
def V.nonneg (u : V) := decide (0≤u.x ∧ 0≤u.y ∧ 0≤u.z)

end PL01.Family.Interp.Table.Example
