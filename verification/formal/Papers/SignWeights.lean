import Papers.SignUnscale
/-! Dimensionless form. Tbar = T/z, Bbar = z B₁, θ = z y and q = z².
The derivative in Ω is computed with respect to θ before substitution. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
variable {q t u y m β z ℓ p k b r w e a j v x d h : ℝ}

def Tbar (q y : ℝ) := 8*(1+y)/K q y
def Bbar (q y m : ℝ) := q*(Tbar q y-y)+m*(1-q*y*Tbar q y)
def dT (q y : ℝ) := 8*(K q y-(1+y)*(q*(8-2*y)))/(K q y)^2
def nu (q y ℓ : ℝ) := 1-ℓ*q*y*y
def Om (q y ℓ p : ℝ) :=
  W q y*dT q y+p*W q y/nu q y ℓ+
  3*q*y*(1-ℓ)*Tbar q y/nu q y ℓ-q*(Tbar q y)^2
def Jone (q y ℓ p m : ℝ) :=
  (Tbar q y*Bbar q y m+(1-m*y)*Om q y ℓ p)*(nu q y ℓ)/W q y+(1-ℓ)*m*y
def Hone (q y ℓ p m : ℝ) := Jone q y ℓ p m+ℓ*y*Bbar q y m
def loss (q y m : ℝ) := 1-8*(1-m*y)/K q y

namespace Zone
variable (D : Zone q y ℓ)
include D
lemma der : HasDerivAt (Tbar q) (dT q y) y := by
  have hk := D.kpos
  have e : HasDerivAt (K q) (q*(8-2*y)) y := by
    unfold K
    convert ((hasDerivAt_id' y).const_mul q |>.mul ((hasDerivAt_id' y).const_sub 8)).const_add 9 using 1 <;> first | rfl | ring
  unfold Tbar dT
  convert (((hasDerivAt_id' y).const_add 1).const_mul 8).div e hk.ne' using 1 <;> first | rfl | ring

lemma bbar (m : ℝ) : Bbar q y m=slope q y m*W q y/K q y := by
  have hk := D.kpos
  unfold Bbar Tbar
  field_simp
  unfold K slope W
  ring

lemma end_loss (m : ℝ) : q+m-Bbar q y m=q*(1+y)*loss q y m := by
  have hk := D.kpos
  unfold loss Bbar Tbar
  field_simp
  unfold K
  ring

lemma osign : Om q y ℓ ℓ=C q y ℓ 1/(nu q y ℓ*K q y^2) := by
  have hk := D.kpos
  have hn : 0<nu q y ℓ := D.npos
  have he : N q y ℓ 1=nu q y ℓ := rfl
  unfold Om dT Tbar C
  rw [he]
  field_simp
  ring

lemma jsign (m : ℝ) : Jone q y ℓ ℓ m=J q y ℓ 1 m/(W q y*K q y^2) := by
  have hk := D.kpos
  have hn : 0<nu q y ℓ := D.npos
  have hw := D.wpos
  have he : N q y ℓ 1=nu q y ℓ := rfl
  rw [Jone,D.osign,D.bbar,J,he,Tbar]
  field_simp

lemma hsign (m : ℝ) : Hone q y ℓ ℓ m=H q y ℓ 1 m/(W q y*K q y^2) := by
  have hk := D.kpos
  have hw := D.wpos
  rw [Hone,D.jsign,D.bbar,H]
  field_simp

lemma lsign (m : ℝ) : loss q y m=base q y m/K q y := by
  have hk := D.kpos
  unfold loss base
  field_simp

lemma rsig :
    (1-ℓ*q+ℓ*q*(1+y)*loss q y 1)/(1+ℓ*q*y)=ratio q y ℓ 1/(K q y*(1+ℓ*q*y)) := by
  have hk := D.kpos
  have hv := D.lpos
  rw [D.lsign,ratio]
  field_simp
end Zone
end PL01.Family.PG.Polys
