import Family.RWall
/-! Evaluation of the two-query lottery with mass three quarters on the long probe. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


variable {q : Params} {F : Smooth E} {A B P C₀ C₁ : E} {a t : ℝ}

omit [CompleteSpace E] in
lemma price_path {D U : ℝ} {v Z : E} (ht : 0 < t)
    (hv : t^3*‖v‖^2 ≤ 2*(2*q.mass a*t^2)^2*U)
    (hh : q.mass a*(1-(1-2*q.mass a*t^2)^2)*U ≤ D+⟪Z,v⟫) :
    q.gain a t*t^3*U ≤ t*D+‖Z‖^2 := by
  have he : t^2*‖v‖^2 ≤ 8*(q.mass a)^2*t^3*U := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hv]
  have hy := sq_nonneg ‖Z-(t/2) • v‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hy
  unfold Params.gain
  linarith only [he,hy,mul_le_mul_of_nonneg_left hh ht.le]

lemma Round.price (s : Round q F A B P C₀ C₁) (w : Prices q a t)
    (hm : Model (t^3) F) (hs : 2*q.mass a*t^2 ∈ Icc (0:ℝ) 1) :
    q.gain a t*t^3*credit F (q.xT A)+t^2*‖A‖^2 ≤ F.f 0-avg q F A B P := by
  have hd := pow_pos w.pos 3
  obtain ⟨v,hv,hf⟩ := hm.slide hd (q.xT A) hs
  have hp := price_path w.pos hv (s.combine w hf)
  have hl : 0 ≤ shortFee q F A := hm.fees hd _ _
  have hk : 0 ≤ lastFee q F A B P := by
    unfold lastFee
    linarith only [hm.fees hd (q.xB A) (q.xC A B),hm.fees hd (q.xB A) (q.xC A (B+P))]
  have he : 0 ≤ extraFee q F A := hm.fees hd _ _
  have hb := w.bound hl hk he (P:=P) (A:=A) (B:=B)
    (by rw [s.middle];exact hm.fees hd _ _) (mix C₀ C₁)
  rw [s.decrease]
  linarith only [hb,hp,sq_nonneg ‖C₁-C₀+q.b • P‖]

open Scheme

theorem Round.expected (z : Short a t)
    (s : Round (scheme a t) F A B P C₀ C₁) (hm : Model (t^3) F) :
    (scheme a t).gain a t*t^3*F.f 0 ≤ F.f 0-avg (scheme a t) F A B P := by
  have he := s.energy hm z.prices.d
  have ht := mul_le_mul_of_nonneg_left he (mul_nonneg z.gain_pos.le (pow_nonneg z.pos.le 3))
  have hw : 7*(scheme a t).gain a t*t ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right z.gain.2 z.pos.le,z.tiny]
  linarith only [s.price z.prices hm z.step,ht,
    mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg t) (sq_nonneg ‖A‖))]

/-- A deterministic branch. It takes two value-gradient queries. -/
def branch (q : Params) (j : Bool) : Alg E
  | [] => 0
  | [(_,g)] => if j then q.xT (-g) else q.xB (-g)
  | (_,g) :: (_,g') :: _ => q.xC (-g) (-g')

def expected (q : Params) (F : Smooth E) :=
  (3*F.f (query F (branch q false) 2)+F.f (query F (branch q true) 2))/4

theorem lottery (z : Short a t) (hm : Model (t^3) F) :
    expected (scheme a t) F ≤ (1-(scheme a t).gain a t*t^3)*F.f 0 := by
  let q := scheme a t
  let A := negGrad F 0
  let B := negGrad F (q.xB A)
  let P := negGrad F (q.xT A)-B
  have he : negGrad F (q.xT A)=B+P := (add_sub_cancel _ _).symm
  have s : Round q F A B P (negGrad F (q.xC A B)) (negGrad F (q.xC A (B+P))) :=
    ⟨rfl,rfl,he,rfl,rfl⟩
  have hj := Round.expected z s hm
  have eq : expected q F=avg q F A B P := by
    rw [avg,←he]
    rfl
  rw [eq]
  linarith only [hj]
