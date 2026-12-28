import Papers.NoiseNarrow
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

/-! A finite polynomial witness, continued constantly after its last index.
The function e represents (1+j)Eⱼ in scale-free coordinates. -/
structure Curve where
  b : ℝ
  f : ℝ → ℝ
  l : ℝ → ℝ
  e : ℝ → ℝ
  r : ℝ → ℝ

namespace Curve
variable (P : Curve)
def atIndex (x : ℝ) := min (x/P.b) 1
def point (d : ℝ) (i : ℚ) : Row :=
  let u := P.atIndex i
  ⟨d*P.l u,d*(P.f u-(1+(i:ℝ))*P.l u-P.r u^2/2),√d*P.r u,d*P.e u/(1+(i:ℝ))⟩
def G (u : ℝ) := P.f u-(1+P.b*u)*P.l u+a*P.r u^2/2
def chord (u v : ℝ) :=
  P.f u-P.f v-P.b*(u-v)*(P.l u-P.e v)-(P.r u-P.r v)^2/2
def wall (h u v : ℝ) :=
  (1+P.b*u)*(h-v)+β*(P.b*u)*v^2-P.f u-(P.b*u)*P.e u-P.r u^2/2+v*P.r u
def floor (h v : ℝ) := h-v+β*v^2
def start (d h v : ℝ) : Row := ⟨d*floor h v,-β*d*v^2,√d*v,0⟩

structure Good : Prop where
  bp : 0<P.b
  pos : ∀ v∈Icc (0:ℝ) 1,0≤P.l v ∧ 0≤P.r v ∧ 0≤P.e v
  last : P.l 1=0 ∧ P.e 1=0
  cross : ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,0≤P.chord u v

structure Pays (d c u x : ℝ) : Prop where
  good : P.Good
  dp : 0<d
  cp : 0≤c
  disk : u^2+x^2≤1
  pays : ∀ w∈Icc (0:ℝ) 1,c*a*X*(Y+P.b*w*x*X-√(Y^2+(P.b*w)^2*X^2)) ≤ d*P.G w
  tail : c*a*X*Y*(1-u)≤d*P.G 1

variable {P}
namespace Good
variable (F : P.Good)
include F
lemma coord (hx : 0≤x) : P.atIndex x∈Icc (0:ℝ) 1 :=
  ⟨le_min (div_nonneg hx F.bp.le) zero_le_one,min_le_right _ _⟩

lemma stops (_hx : 0≤x) : P.b*P.atIndex x≤x ∧
    (x-P.b*P.atIndex x)*P.l (P.atIndex x)=0 ∧ (x-P.b*P.atIndex x)*P.e (P.atIndex x)=0 := by
  rcases le_total x P.b with he|he
  · rw [atIndex,min_eq_left ((div_le_one F.bp).mpr he),mul_div_cancel₀ _ F.bp.ne']
    simp
  rw [atIndex,min_eq_right ((one_le_div F.bp).mpr he),F.last.1,F.last.2]
  simp [he]

lemma point_pos (hd : 0<d) (hi : 0< i) :
    0≤(P.point d i).l ∧ 0≤(P.point d i).r ∧ 0≤(P.point d i).e := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  obtain ⟨hl,hr,he⟩ := F.pos _ (F.coord hp.le)
  simp only [point]
  exact ⟨mul_nonneg hd.le hl,mul_nonneg (sqrt_nonneg _) hr,
    div_nonneg (mul_nonneg hd.le he) (by positivity)⟩

lemma ordinary (hd : 0<d) (hi : 0< i) (hj : 0<j) :
    Cross i j (P.point d i) (P.point d j) := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  have hq : 0<(j:ℝ) := by exact_mod_cast hj
  have h₀ := F.coord hp.le
  have h₁ := F.coord hq.le
  have hs := F.stops hp.le
  have ht := F.stops hq.le
  have he := F.cross _ h₀ _ h₁
  have h₂ := sub_nonneg.mpr hs.1
  have h₃ := sub_nonneg.mpr ht.1
  have h₄ := (F.pos _ h₀).1
  have h₅ := (F.pos _ h₁).2.2
  have hx : 0≤P.f (P.atIndex i)-P.f (P.atIndex j)-
      ((i:ℝ)-j)*(P.l (P.atIndex i)-P.e (P.atIndex j))-(P.r (P.atIndex i)-P.r (P.atIndex j))^2/2 := by
    unfold chord at he
    linear_combination he+hs.2.1+ht.2.2+
      ((i:ℝ)-P.b*P.atIndex i)*h₅+((j:ℝ)-P.b*P.atIndex j)*h₄
  have hv : (1+(j:ℝ))*((j:ℝ)-i)*(d*P.e (P.atIndex j)/(1+(j:ℝ))) =
      ((j:ℝ)-i)*(d*P.e (P.atIndex j)) := by field_simp
  simp only [Cross,point,Rat.cast_sub,hv,mul_pow,sq_sqrt hd.le]
  linear_combination d*hx - P.r (P.atIndex i)*P.r (P.atIndex j)*sq_sqrt hd.le
end Good
end Curve

end PL01.Family.Coin.Noise
