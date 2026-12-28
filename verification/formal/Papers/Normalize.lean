import Family.IPCaps
/-! Paper II §11. Recentring and rescaling of the actual interpolation tables. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Interp.Table
variable {n k : ℕ} {a m t : ℝ} {q : ℕ → ℝ}
variable {A : Fin (n+1) → Fin (n+1) → ℝ} {d : Fin (n+1) → Site E}
variable {Y : Fin (n+1) → ℕ → E} {X : Fin (n+1) → ℝ → E}


def shift (b : E) (t : ℝ) (z : E) := t • (z-b)
def ren (b : E) (t : ℝ) (s : Site E) : Site E := ⟨shift b t s.x, t^2*s.val, t • s.g⟩

omit [CompleteSpace E] in
lemma delta (b : E) (t : ℝ) (x y : E) :
    shift b t x - shift b t y = t • (x-y) := by
  rw [shift,shift,← smul_sub,sub_sub_sub_cancel_right]

omit [CompleteSpace E] in
lemma energy (b : E) (t : ℝ) (s : Site E) : (ren b t s).rest = t^2*s.rest := by
  simp only [Site.rest,ren,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

omit [CompleteSpace E] in
lemma center (b : E) (t : ℝ) (s : Site E) : (ren b t s).y = shift b t s.y := by
  simp only [Site.y,ren,shift,← smul_sub,sub_right_comm s.x b s.g]

omit [CompleteSpace E] in
lemma rad (b : E) (t a : ℝ) (s : Site E) : (ren b t s).radius a = |t| * s.radius a := by
  rw [Site.radius,energy,show 2 * (t^2*s.rest)/a = t^2*(2*s.rest/a) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,Site.radius]

omit [CompleteSpace E] in
lemma wall (b : E) (t m : ℝ) (s : Site E) (x : E) :
    (ren b t s).test m (shift b t x) = t^2*s.test m x := by
  rw [Site.test,energy,center,delta,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change _ + ⟪t • s.g, t • (x-s.y)⟫ - _ = _
  rw [real_inner_smul_left,real_inner_smul_right,Site.test]
  ring

omit [CompleteSpace E] in
lemma norm_delta (b : E) (t : ℝ) (x y : E) :
    ‖shift b t x - shift b t y‖ = |t| * ‖x-y‖ := by rw [delta,norm_smul,Real.norm_eq_abs]

omit [CompleteSpace E] in
lemma recenter (H : Matches A d) (b : E) (t : ℝ) : Matches A (fun i => ren b t (d i)) := by
  intro i
  simp only [ren,shift,H i,smul_comm (A i _) t,← Finset.smul_sum]
  rw [← smul_sub,sub_right_comm]

omit [CompleteSpace E] in
lemma ren_grid (G : Grid a m d k q Y) (b : E) (t : ℝ) :
    Grid a m (fun i => ren b t (d i)) k q (fun i j => shift b t (Y i j)) := by
  refine ⟨fun i => by rw [energy]; exact mul_nonneg (sq_nonneg _) (G.nn i),
    fun i => by rw [center,G.tip],?_,?_,fun hm i j => by rw [G.common hm i j]⟩
  · intro i j hj
    rw [norm_delta,rad,mul_left_comm (q j - q (j+1))]
    exact mul_le_mul_of_nonneg_left (G.segment i j hj) (abs_nonneg _)
  · intro i j hj l
    rw [wall,energy,mul_left_comm ((q j)^2)]
    exact mul_le_mul_of_nonneg_left (G.test i j hj l) (sq_nonneg _)

omit [CompleteSpace E] in
lemma ren_inner (G : InnerGrid a m d k q Y) (b : E) (t : ℝ) :
    InnerGrid a m (fun i => ren b t (d i)) k q (fun i j => shift b t (Y i j)) := by
  refine ⟨ren_grid G.toGrid b t,?_⟩
  intro i j hj l
  have h := G.mid i j hj l
  unfold Middle at *
  rw [wall,wall,energy,norm_delta,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

def weight (c : ℝ) := √(1/c)

omit [CompleteSpace E] in
lemma rescale_val (hc : 0 < t) (b : E) (s : Site E) : (ren b (weight t) s).val = s.val/t := by
  change (√(1/t))^2 * s.val = _
  rw [Real.sq_sqrt (by positivity)]
  ring

omit [CompleteSpace E] in
lemma rescale_start (d : Fin (n+1) → Site E) (h0 : 0 < (d 0).val) :
    (ren (d 0).x (weight (d 0).val) (d 0)).x = 0 ∧
    (ren (d 0).x (weight (d 0).val) (d 0)).val = 1 :=
  ⟨by simp [ren,shift],by rw [rescale_val h0,div_self h0.ne']⟩

end Interp.Table
end PL01.Family
