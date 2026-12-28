import Papers.CoinScale
import Papers.JointRuns
/-! Paper III. Strict, uniform improvement from the corrected two-branch formula,
conditional on the scalar certificate and the stated contact and span conditions. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {p t : ℝ}

omit [CompleteSpace E] in
lemma score (C : Certificate P T Q d β δ)
    (H : Coupled a d ζ g f Z Z') {w : ℝ}
    (hx : Probes g d β δ (-ζ) ((-ζ)*w+(-ζ)*P.U 2))
    (hy : Probes f d β δ ζ (ζ*w+ζ*P.U 2)) :
    (g 2).val+(f 2).val-2*Q*(g 0).val =
      ζ*(P.U 1*corr g f-w*second g f)-pairCost P T g f Z Z' := by
  have h₁ := C.master hx (travel H.minus 0) (travel H.minus 1)
  have h₂ := C.master hy (travel H.plus 0) (travel H.plus 1)
  rw [changeTerm] at h₁ h₂
  rw [← H.same] at h₂
  unfold pairCost cost corr diff second
  rw [inner_sub_right,inner_sub_right]
  linear_combination h₁+h₂

def Profile.shift (R : Profile P T d) (t : ℝ) := P.U 2+t*T.ψ R.V 2
def Profile.budget (R : Profile P T d) (β : ℝ) := move β (R.shift 1)

lemma Profile.move_le (R : Profile P T d) (ht : t ∈ Ioo (0:ℝ) 1) (β : ℝ) :
    move β (R.shift t) ≤ R.budget β := by
  have hu : 0≤P.U 2 := (P.law 2).total_pos
  have hj := R.last
  have hp := ht.1
  unfold budget move shift
  rw [abs_of_nonneg (by positivity : 0 ≤ P.U 2+t*T.ψ R.V 2),
    abs_of_nonneg (by positivity : 0 ≤ P.U 2+1*T.ψ R.V 2)]
  linarith only [mul_le_mul_of_nonneg_right ht.2.le hj.le]

def Profile.permitted (R : Profile P T d) (p β t : ℝ) :=
  small (R.growth (R.budget β)) (R.coeff (2*(3+d))) (P.U 1) (R.pressure p) t

variable {P T : Law (p/(1-p))}

theorem normalized (C : Certificate P T Q d β δ) (R : Profile P T d)
    (hp : 0<p) (hp' : p<1) (hd : 0<d) (ht : R.permitted p β t)
    {F : Smooth E} (hF : Lift.convexPL p F) (h₀ : F.f 0=1) :
    F.f (out F d β δ (R.shift t) (-(t^2)))+F.f (out F d β δ (R.shift t) (t^2)) ≤
      2*Q - R.pressure p/2*t^5 := by
  have ha := div_pos hp (sub_pos.mpr hp')
  have hn (x : E) : 0≤F.f x := hF.2.2.1 ⟨x,rfl⟩
  have hg : ‖F.g 0‖ ≤ 2 := by nlinarith only [F.descent hn 0,h₀]
  have he : 2*p ≤ ‖F.g 0‖^2 := by simpa [h₀] using hF.2.1 0
  have hz := pow_pos ht.1 2
  have hz' : t^2 ≤ 1 := pow_le_one₀ ht.1.le ht.2.1.le
  have hv : 0 ≤ R.budget β := by unfold Profile.budget move;positivity
  obtain ⟨Z,Z',H⟩ := joint hp hp' hF d β δ (R.shift t) (t^2)
  have hL := (cost_pos P T H.minus ha).trans (H.left_cost P T ha)
  have h1 := H.cost_bound R ha hz hv (fun i =>
    (distance hz hg d β δ (R.shift t) i).trans
      (mul_le_mul_of_nonneg_right (R.move_le ⟨ht.1,ht.2.1⟩ β) hz.le))
  have h2 := H.pressure_bound R ha (by linarith) hz hg he
    (by positivity) (second_size hd hz hz' hg β δ (R.shift t))
  rw [← pow_mul,show (2:ℕ)*2=4 from rfl] at h2
  have hu : 0≤P.U 1 := (P.law 1).total_pos
  have pay' := pay (R.growth_pos ha hv) hu ht hL H.tips.2.2 h1 h2
  have hh := score C H (probe F d β δ (-(t^2)) (P.U 2) (t*T.ψ R.V 2))
    (probe F d β δ (t^2) (P.U 2) (t*T.ψ R.V 2))
  let x := run F d β δ (R.shift t) (-(t^2))
  let y := run F d β δ (R.shift t) (t^2)
  have h0 : (x 0).val=1 := h₀
  change (x 2).val+(y 2).val ≤ _
  rw [h0] at hh
  linear_combination hh + pay'

end Coin
end TwoQuery.Dual
end PL01.Family
