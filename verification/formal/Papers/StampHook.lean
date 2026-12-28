import Papers.StampHorner
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
structure Rule where
  b : ℕ
  d : ℕ
  k : ℕ
  F : List ℤ
  R : List ℤ
  L : List ℤ
  E : List ℤ

namespace Rule
variable (D : Rule)
def path : Curve :=
  ⟨D.b/D.d, fun u => poly u D.F/D.k, fun u => poly u D.L/D.k,
    fun u => poly u D.E/D.k, fun u => poly u D.R/D.k⟩

def hook (A B : Plot) : Plot :=
  (OfNat.ofNat (2*D.k) : Plot)*((OfNat.ofNat D.d : Plot)*quad A B D.F-
    (OfNat.ofNat D.b : Plot)*dif A B D.L)-
      (OfNat.ofNat D.d : Plot)*(dif A B D.R)^2

def expr (x y : ℝ) :=
  poly x D.F-poly y D.F-(x-y)*grad y D.F

lemma link (A B : Plot) (p : Point) :
    (A.val p-B.val p)^2*(D.hook A B).val p=
    2*(D.k:ℝ)*(D.d*D.expr (A.val p) (B.val p)-
      D.b*(A.val p-B.val p)*(poly (A.val p) D.L-poly (B.val p) D.L))-
      D.d*(poly (A.val p) D.R-poly (B.val p) D.R)^2 := by
  simp only [hook,Plot.times,Plot.minus,Plot.numeral,Plot.pow,expr,
    Nat.cast_mul,Nat.cast_ofNat]
  rw [←val_dif A B p D.R,←val_dif A B p D.L,←val_dif A B p D.F,←mul_sub,←val_quad]
  ring

lemma chord_identity (hd : 0<D.d) (hk : 0<D.k)
    (hs : ∀ t, (D.d:ℝ)*grad t D.F=D.b*(poly t D.L-poly t D.E))
    (A B : Plot) (p : Point) :
    (A.val p-B.val p)^2*(D.hook A B).val p=
      2*(D.k:ℝ)^2*D.d*D.path.chord (A.val p) (B.val p) := by
  have h₁ : (0:ℝ)<D.d := by exact_mod_cast hd
  have h₂ : (0:ℝ)<D.k := by exact_mod_cast hk
  rw [link,expr,path,chord]
  dsimp
  field_simp
  linear_combination -2*(D.k:ℝ)*(A.val p-B.val p)*hs (B.val p)
end Rule

end PL01.Family.Coin.Noise.Stamp
