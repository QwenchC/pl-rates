import Family.YView
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
/-! Paper VI §4. Infinite rational constraint system. The variables U,Xc are
cu,cx. Write T=d², B=dλ. We retain nonnegative radii rather than their squares.
Root is an auxiliary bound with root^4 ≤ T. The zero-bend data can always be
set to zero when T=0. Cross inequalities are multiplied by 1+j. -/
def a : ℝ := √(1/2)
def W := 1+2*a
def M := 2*W
def κ := 1/M
def β := (1+a)/2
def X := √(M/a)
def Y := √M
def m := W*X*Y
def n := X^2
def L := 4*W^2*√(a/W)
def g₀ := κ*(1-a)
def r₀ := (L/(4*g₀))^(1/3:ℝ)
def C := 3*L*r₀/4
def length := √(m^2+n^2)
def B := m+length

structure Row where
  l : ℝ
  p : ℝ
  r : ℝ
  e : ℝ

structure Turn where
  k : ℝ
  b : ℝ
  r : ℝ

structure Plan where
  root : ℝ
  T : ℝ
  fee : ℝ
  α : ℝ
  U : ℝ
  Xc : ℝ
  row : ℚ → Row
  turn : ℚ → Turn

def Plan.far (A : Plan) : Row := ⟨A.fee,0,0,0⟩
def Plan.bend (A : Plan) (v : ℚ) : Row :=
  let D := A.turn v
  ⟨A.fee-D.k+a*D.r^2/2,-β*D.r^2,D.r,0⟩
def Cross (i j : ℚ) (s t : Row) :=
  t.p-s.p+t.r^2-s.r*t.r+(1+(j:ℝ))*(j-i:ℚ)*t.e ≤ (1+(j:ℝ))*(s.l-t.l)
def Target (c x α : ℝ) (i : ℚ) (s : Row) :=
  a*X*(c*Y+(i:ℝ)*x*X-c*√(Y^2+(i:ℝ)^2*X^2)) ≤ s.p+β*s.r^2+(i:ℝ)*α

structure Valid (c : ℝ) (A : Plan) : Prop where
  cost : 0 ≤ A.fee
  extra : 0 ≤ A.α
  root : 0 ≤ A.root
  bound : A.root^4 ≤ A.T
  disk : A.U^2+A.Xc^2 ≤ c^2
  pos : ∀ i>0, 0 ≤ (A.row i).l ∧ 0 ≤ (A.row i).r ∧ 0 ≤ (A.row i).e
  goal : ∀ i>0, Target c A.Xc A.α i (A.row i)
  cross : ∀ i>0, ∀ j>0, Cross i j (A.row i) (A.row j)
  far : ∀ j>0, Cross 0 j A.far (A.row j)
  rad : ∀ v∈Ioo (0:ℚ) 1, 0 ≤ (A.turn v).r
  rate : ∀ v∈Ioo (0:ℚ) 1, κ*A.T*(1-v) ≤ (A.turn v).b
  tip : ∀ v∈Ioo (0:ℚ) 1, (v:ℝ)*(A.turn v).b+(A.turn v).r^2/2 ≤ (A.turn v).k
  step : ∀ v∈Ioo (0:ℚ) 1, ∀ w∈Ioo (0:ℚ) 1, (A.turn w).k+((A.turn w).r-(A.turn v).r)^2/2 ≤
    (A.turn v).k+(A.turn v).b*((w:ℝ)-v)
  floor : ∀ v∈Ioo (0:ℚ) 1, 0 ≤ (A.bend v).l
  source : ∀ v∈Ioo (0:ℚ) 1, ∀ j>0, Cross 0 j (A.bend v) (A.row j)

def gain (c : ℝ) (A : Plan) := m*(A.U+c)+n*A.Xc
def score (c : ℝ) (A : Plan) := L*A.root-A.fee-2*a*A.α+gain c A
def values (c : ℝ) : Set ℝ := {x | ∃ A, Valid c A ∧ score c A=x}
def H (c : ℝ) := sSup (values c)

lemma ap : 0<a := by unfold a;positivity
lemma aa : a^2=1/2 := sq_sqrt (by norm_num)
lemma au : a<1 := by nlinarith only [aa,ap]
lemma wp : 0<W := by unfold W;linarith [ap]
lemma mp : 0<M := mul_pos (by norm_num) wp
lemma kp : 0<κ := one_div_pos.mpr mp
lemma xp : 0<X := sqrt_pos.mpr (div_pos mp ap)
lemma yp : 0<Y := sqrt_pos.mpr mp
lemma mpos : 0< m := mul_pos (mul_pos wp xp) yp
lemma npos : 0< n := sq_pos_of_pos xp
lemma len : 0<length := sqrt_pos.mpr (add_pos (sq_pos_of_pos mpos) (sq_pos_of_pos npos))
lemma lp : 0<L := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos wp)) (sqrt_pos.mpr (div_pos ap wp))
lemma gp : 0<g₀ := mul_pos kp (sub_pos.mpr au)
lemma rpos : 0<r₀ := Real.rpow_pos_of_pos (div_pos lp (mul_pos (by norm_num) gp)) _
lemma bp : 0<β := by unfold β;linarith [ap]
lemma g_eq : g₀=κ/(4*β) := by
  rw [eq_div_iff (mul_pos (by norm_num) bp).ne',g₀,β]
  linear_combination -2*κ*aa

variable {c : ℝ} {A : Plan}
lemma Valid.t (h : Valid c A) : 0≤A.T := (by positivity : 0≤A.root^4).trans h.bound

end PL01.Family.Coin.Noise
