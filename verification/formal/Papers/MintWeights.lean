import Papers.MintCodes
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

structure Qty where
  g : ℤ
  l : ℤ
  e : ℤ
  t : ℤ
  h : ℤ

def amount (G : Market) (I : Node) := G.U*(I.idx:ℝ)-G.V*I.tax

namespace Qty
variable (q p : Qty)
def add := Qty.mk (q.g+p.g) (q.l+p.l) (q.e+p.e) (q.t+p.t) (q.h+p.h)
def mult (n : ℕ) := Qty.mk (n*q.g) (n*q.l) (n*q.e) (n*q.t) (n*q.h)
def charge (I : Node) (s : Row) :=
  q.g*term s+(q.l:ℝ)/D*s.l+(q.e:ℝ)/(D:ℝ)^2*s.e+
    ((q.t:ℝ)+a*q.h)/(2*I.v)*s.r^2

def total (G : Market) (I : Node) := q.charge I (G.row I.idx)-q.g*amount G I

def check := 0≤q.g ∧ 0≤q.l ∧ 0≤q.e ∧
  0≤q.t*Q+707106781186547524*q.h ∧ 0≤q.t*Q+707106781186547525*q.h
instance : Decidable q.check := by unfold check;infer_instance

lemma total_add (G : Market) (I : Node) :
    (q.add p).total G I=q.total G I+p.total G I := by
  simp only [total,charge,add,Int.cast_add]
  ring

lemma charge_mult (n : ℕ) (I : Node) (s : Row) :
    (q.mult n).charge I s=n*q.charge I s := by
  simp only [charge,mult,Int.cast_mul,Int.cast_natCast]
  ring

lemma term_good (h : q.check) : 0≤(q.t:ℝ)+a*q.h := by
  have e : 0≤(q.t:ℝ)*Q+707106781186547524*q.h := by exact_mod_cast h.2.2.2.1
  have f : 0≤(q.t:ℝ)*Q+707106781186547525*q.h := by exact_mod_cast h.2.2.2.2
  apply nonneg_of_mul_nonneg_left _ qp
  rcases le_total 0 (q.h:ℝ) with hh|hh
  · linarith only [e,mul_le_mul_of_nonneg_right ((div_le_iff₀ qp).mp a_bounds.1) hh]
  linarith only [f,mul_le_mul_of_nonpos_right ((le_div_iff₀ qp).mp a_bounds.2) hh]

lemma positive (G : Market) (I : Node) (hi : I.check) (he : I.cap) (h : q.check) :
    0≤q.total G I := by
  have hr := I.range hi
  have hh : amount G I≤ term (G.row I.idx) := (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (I.err_le he) G.nn) _).trans (G.floor _ hr)
  have hs := G.pos _ hr
  have h₁ : 0≤(q.l:ℝ) := by exact_mod_cast h.2.1
  have h₂ : 0≤(q.e:ℝ) := by exact_mod_cast h.2.2.1
  have h₃ : 0≤(q.g:ℝ) := by exact_mod_cast h.1
  rw [total,sub_nonneg,charge]
  exact ((mul_le_mul_of_nonneg_left hh h₃).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hs.1))).trans
      ((le_add_of_nonneg_right (mul_nonneg (by positivity) hs.2)).trans
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg (q.term_good h) (by positivity))
          (sq_nonneg _))))
end Qty

end PL01.Family.Coin.Noise.Price
