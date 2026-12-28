import Papers.FlintUniform
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

structure Play {p : Ix N} {K : Couple N p.val} (T : Tail K) (q : Ix N) (δ L : ℝ)
    (F : Smooth E) (X : E → ℝ → E) : Prop where
  data : Window T q δ L
  law : Fixed.State F δ
  path : Walks (δ^2) 0 (Coin.site F) X

def space (K : Couple N k) (δ : ℝ) (F : Smooth E) (D : Mat N) :=
  margin k δ F (K.block δ) (K.row δ) D
def traceX (k : ℕ) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D : Mat N) :=
  Star.shift δ F X (positions F D k)
def gapsAt (k : ℕ) (F : Smooth E) (D : Mat N) :=
  allGaps k D (record F D) (losses F D)
def book (K : Couple N k) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D : Mat N)
    (Z : E) (c : ℝ) :=
  Saddle.score (vectors F D) (record F D) δ (Star.high δ F D k) (gapsAt k F D)
    (K.row δ).t (traceX k δ F X D) Z c
def readX (K : Couple N k) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D : Mat N) (A : Jet (Ix N)) :=
    traceX k δ F X D (A.t/(K.row δ).t)
def slack (K : Couple N k) (δ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D : Mat N) (A : Jet (Ix N)) :=
  Saddle.slack (vectors F D) δ (Star.high δ F D k) (gapsAt k F D) (K.row δ).t
    (readX K δ F X D A) A

namespace Play
variable (S : Play T q δ L F X)
include S

lemma nonneg (D : Mat N) : 0≤ space K₀ δ F D :=
  S.data.pt.margin_nn K₀.hk S.law D

lemma previous (D : Mat N) (hi : i<N) :
    losses F D i≤2*space K₀ δ F D := by
  have h₁ := losses_nn S.law S.data.dt D
  have h₂ : losses F D i≤Core.charges (losses F D) N :=
    single_le_sum (fun j _ => h₁ j) (Finset.mem_range.mpr hi)
  have h₃ := mul_nonneg S.data.earn_pos.le (S.data.pt.space K₀.hk S.law D)
  unfold space margin
  linarith only [h₂,h₃]

lemma trial (D : Mat N) : Saddle.Trial (vectors F D) (record F D) δ (Star.high δ F D p.val)
    (gapsAt p.val F D) (traceX p.val δ F X D) (K₀.row δ).t :=
  ⟨gram_record _ _,Star.test S.path S.data.dt D K₀.hk.le,S.data.dt,high_nn S.data.dt D F _,S.data.row_pos⟩

lemma total_cost (D : Mat N) :
    book K₀ δ F X D 0 0 (K₀.row δ)≤L*space K₀ δ F D := by
  have he := S.data.earn_pos
  have hd := S.data.pt.price.dp
  have ht := S.data.row_pos
  have hv : 0≤feeRatio K₀ δ := div_nonneg (div_nonneg hd.le ht.le) he.le
  have h : book K₀ δ F X D 0 0 (K₀.row δ)=
      feeRatio K₀ δ*(earn (K₀.block δ)*room p.val δ F (K₀.row δ) D) := by
    unfold book
    rw [(S.trial D).end_score,Saddle.invoice,feeRatio,room,Saddle.bound,gapsAt]
    field_simp
  rw [h]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hv)
    (mul_le_mul_of_nonneg_right S.data.ratio (S.nonneg D))
  exact le_add_of_nonneg_right
    (div_nonneg (charges_nn (losses_nn S.law S.data.dt D) _) (by norm_num))
end Play

end PL01.Family.Coin.Fixed.Core.Star.Fair
