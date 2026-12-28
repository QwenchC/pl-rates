import Papers.StampFit
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

def sheet (A : Plot → Plot) : Plot → Plot → Plot := fun x _ => A x
def univar (f : ℝ → ℝ) := fun x (_:ℝ) => f x

lemma fit_one {P : Plot → Plot} {f : ℝ → ℝ} (h : Continuous f)
    (he : ∀ X p,(P X).val p=f (X.val p)) :
    Fit (univar f) (sheet P) :=
  ⟨h.comp continuous_fst,fun X _ p hp => by rw [sheet,he] at hp;exact hp⟩

lemma certify {f : ℝ → ℝ} (h : Box (univar f) 0 1 0 1) (hx : x∈Icc (0:ℝ) 1) : 0≤f x :=
  rectangle h x hx 0 ⟨le_rfl,zero_le_one⟩

namespace Rule
variable (D : Rule)
def eval (A : Plot) (l : List ℤ) := Plot.frac 1 D.k*sumP A l
def V (A : Plot) := Plot.frac D.b D.d*A
def lower (A : Plot) :=
  D.eval A D.F-(1+D.V A)*D.eval A D.L+
    Plot.frac 70710678118654 100000000000000*D.eval A D.R^2*Plot.frac 1 2
def height (A : Plot) (q : Plot) :=
  (1+D.V A)*q-D.eval A D.F-D.V A*D.eval A D.E-D.eval A D.R^2*Plot.frac 1 2
def shift (A : Plot) := D.eval A D.R-(1+D.V A)
def discriminant (A : Plot) :=
  4*((1+Plot.frac 70710678118654 100000000000000)*Plot.frac 1 2)*
    D.V A*D.height A (1-Plot.frac 70710678118655 100000000000000)-D.shift A^2

variable (hk : D.k≠0) (hd : D.d≠0)
include hk
lemma val_eval (A : Plot) (p : Point) (l : List ℤ) :
    (D.eval A l).val p=poly (A.val p) l/D.k := by
  rw [eval,Plot.times,Plot.fraction _ _ hk,val_sum,Nat.cast_one,one_div,inv_mul_eq_div]
omit hk in
include hd in
lemma val_V (A : Plot) (p : Point) : (D.V A).val p=D.path.b*A.val p := by
  rw [V,Plot.times,Plot.fraction _ _ hd,path]

include hd
lemma val_lower (A : Plot) (p : Point) : (D.lower A).val p=D.path.low (A.val p) := by
  simp only [lower,Plot.times,Plot.plus,Plot.minus,Plot.pow,Plot.numeral,
    Plot.fraction 70710678118654 _ (by decide : 100000000000000≠0),
    Plot.fraction 1 _ (by decide : 2≠0),D.val_V hd,D.val_eval hk]
  simp only [low,path,aLo,Nat.cast_ofNat];ring

lemma val_height (A q : Plot) (p : Point) :
    (D.height A q).val p=D.path.base (q.val p) (A.val p) := by
  simp only [height,Plot.times,Plot.plus,Plot.minus,Plot.pow,Plot.numeral,
    Plot.fraction 1 _ (by decide : 2≠0),D.val_V hd,D.val_eval hk]
  simp only [Curve.base,path,Nat.cast_ofNat];ring

lemma val_shift (A : Plot) (p : Point) : (D.shift A).val p=D.path.pre (A.val p) := by
  simp only [shift,Plot.minus,Plot.plus,Plot.numeral,D.val_eval hk,D.val_V hd,path,pre,Nat.cast_one]

lemma val_discriminant (A : Plot) (p : Point) :
    (D.discriminant A).val p=D.path.post (A.val p) := by
  simp only [discriminant,Plot.times,Plot.plus,Plot.minus,Plot.pow,Plot.numeral,
    Plot.fraction 70710678118654 _ (by decide : 100000000000000≠0),
    Plot.fraction 70710678118655 _ (by decide : 100000000000000≠0),
    Plot.fraction 1 _ (by decide : 2≠0),D.val_V hd,D.val_shift hk hd,D.val_height hk hd]
  simp only [post,aLo,aHi,Nat.cast_ofNat,Nat.cast_one,div_eq_mul_inv,one_mul]
end Rule

end PL01.Family.Coin.Noise.Stamp
