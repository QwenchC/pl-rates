import Papers.MintMarkets
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

def D : ℕ := 100000000000000
def Q : ℕ := 1000000000000000000
def floorY : ℕ := 4060207060512871200
def sizeM : ℕ := 4828427124746190100
lemma dp : 0<(D:ℝ) := by norm_num [D]
lemma qp : 0<(Q:ℝ) := by norm_num [Q]

lemma a_bounds : 707106781186547524/(Q:ℝ)≤a ∧ a≤707106781186547525/(Q:ℝ) := by
  unfold Q
  push_cast
  constructor <;> nlinarith only [aa,ap,sq_nonneg (a-707106781186547525/1000000000000000000)]

lemma lowerY : (floorY:ℝ)/Q≤a*X*Y := by
  have he : (a*X*Y)^2=a*M^2 := by
    rw [mul_pow,mul_pow,X,Y,sq_sqrt mp.le,sq_sqrt (div_pos mp ap).le]
    have h := ap
    field_simp
  have h₁ := a_bounds.1
  have h₂ : 4828427124746190096/(Q:ℝ)≤M := by rw [M,W];unfold Q at *;push_cast at *;linarith only [h₁]
  have h₃ := mul_le_mul h₁ (pow_le_pow_left₀ (by have := qp;positivity) h₂ 2)
    (sq_nonneg _) ap.le
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg ap.le xp.le) yp.le)
  rw [he]
  exact le_trans (by norm_num [floorY,Q]) h₃

lemma upperM : M≤(sizeM:ℝ)/Q := by
  have h := a_bounds.2
  unfold M W sizeM Q at *
  push_cast at *
  linarith only [h]

structure Node where
  z : ℕ
  v : ℕ
  r : ℕ
deriving DecidableEq

namespace Node
variable (I : Node)
def idx : ℚ := I.z/D
def test : ℝ := I.v/D
def tax : ℝ := I.r/Q
def check := 0<I.z ∧ I.z≤D ∧ 0<I.v
def cap := sizeM^2*I.z^2≤(I.r^2+2*floorY*I.r)*D^2
instance : Decidable I.check := by unfold check;infer_instance
instance : Decidable I.cap := by unfold cap;infer_instance

lemma cast_idx : (I.idx:ℝ)=I.z/D := by simp [idx]
lemma range (h : I.check) : I.idx∈Ioc (0:ℚ) 1 := by
  have hn : 0<(D:ℚ) := by norm_num [D]
  rw [idx]
  exact ⟨div_pos (by exact_mod_cast h.1) hn,(div_le_one hn).mpr (by exact_mod_cast h.2.1)⟩
lemma test_pos (h : I.check) : 0<I.test := div_pos (by exact_mod_cast h.2.2) dp

lemma err_le (h : I.cap) : err I.idx≤I.tax := by
  have hd := dp
  have hq := qp
  have ht : 0≤I.tax := by unfold tax;positivity
  have hs : (sizeM:ℝ)^2*I.z^2≤((I.r:ℝ)^2+2*floorY*I.r)*D^2 := by
    unfold cap at h; exact_mod_cast h
  have hu : ((sizeM:ℝ)/Q)^2*(I.idx:ℝ)^2≤I.tax^2+2*((floorY:ℝ)/Q)*I.tax := by
    rw [I.cast_idx,tax]
    field_simp
    linarith only [hs]
  rw [err,sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (add_nonneg ht (mul_nonneg (mul_nonneg ap.le xp.le) yp.le))
  rw [err_eq]
  linarith only [hu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mp.le upperM 2)
    (sq_nonneg (I.idx:ℝ)),mul_le_mul_of_nonneg_right lowerY ht]
end Node

end PL01.Family.Coin.Noise.Price
