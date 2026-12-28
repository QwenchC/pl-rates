import Papers.GroveCriterion
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Set Filter Metric
open scoped Topology
variable {B : Grid} {D : Patch B} {P : System} {s t u : ℝ}
  {M N : ℂ → ℂ} {v w : ℝ → ℝ} {e : Expr}

def hull (A : Grid) (X : Box) : Box :=
  let k := (coeffInt X 0).toNat/2
  let b := constant A k (k+1+drift A X)
  { b with ok := X.ok && b.ok }

lemma Holds.hull (S : Zone A z) (H : Holds A z X (fun _ => s)) (ht : t∈Icc 0 s) :
    Holds A z (Plane.hull A X) (fun _ => t) := by
  apply Holds.constant S
  intro y _ he
  let k := (coeffInt X 0).toNat/2
  let b := Plane.constant A k (k+1+drift A X)
  change (X.ok && b.ok)=true at he
  rw [Bool.and_eq_true] at he
  obtain ⟨M,hM⟩ := H.disk he.1
  have hv := (hM.fits 0 (by simp)).real_bounds ⟨S.toRoom,S.hz,by simp⟩
  rw [show (0:ℂ)=(↑(0:ℝ):ℂ) by simp,hM.onReal 0 (by simp),Complex.ofReal_re] at hv
  have hu : (coeffInt X 0:ℝ)≤2*(k:ℝ)+1 := by
    exact_mod_cast (show coeffInt X 0≤2*(k:ℤ)+1 from by dsimp only [k];omega)
  have ht₀ := mul_nonneg A.up_real.le ht.1
  have ht₁ := mul_le_mul_of_nonneg_left ht.2 A.up_real.le
  have hb : |(A.unit:ℝ)*t-k|≤↑(k+1+drift A X:ℕ) := by
    push_cast
    rw [abs_le];constructor <;> linarith [le_trans (le_abs_self _) hv,(show 0≤(drift A X:ℝ) by positivity)]
  have he' : ‖(A.unit:ℂ)*t-k‖≤↑(k+1+drift A X:ℕ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.norm_real,Real.norm_eq_abs] using
      (show ‖Complex.ofReal (A.unit*t-k)‖≤↑(k+1+drift A X:ℕ) by rw [Complex.norm_real, Real.norm_eq_abs];exact hb)
  exact (S.toRoom.fixed (z:=z) (x:=y) he' he.2).flag _

end PL01.Family.TwoQuery.Slate.Plane
