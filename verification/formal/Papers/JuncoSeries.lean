import Papers.BankSharp
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

structure Coeff where
  s : ℝ
  v : ℝ
  a : ℝ
  b : ℝ
  prevA : ℝ
  prevB : ℝ

namespace Coeff
def initial (x y : ℝ) : Coeff := ⟨x,y,x,y,0,0⟩
def update (p ℓ : ℝ) (n : ℕ) (w : Coeff) : Coeff :=
  let s := (w.prevA+w.b)/(n+1:ℝ)
  let v := (p*w.a+ℓ*w.prevB)/(n+1:ℝ)
  ⟨s,v,s+w.prevA,v+ℓ*w.prevB,w.a,w.b⟩
def small (w : Coeff) (n : ℕ) :=
  |w.s|≤1 ∧ |w.v|≤1 ∧
    max |w.a| |w.b| + max |w.prevA| |w.prevB| ≤ (n:ℝ)+1

lemma start (hx : |x|≤1) (hy : |y|≤1) : (initial x y).small 0 := by
  simp [initial,small,hx,hy]

lemma remain {w : Coeff} (D : Domain p ℓ) (H : w.small n) :
    (update p ℓ n w).small (n+1) := by
  let a := max |w.a| |w.b|
  let b := max |w.prevA| |w.prevB|
  have hx : |w.a|≤a := le_max_left _ _
  have hy : |w.b|≤a := le_max_right _ _
  have hs : |w.prevA|≤b := le_max_left _ _
  have ht : |w.prevB|≤b := le_max_right _ _
  have ha : a+b≤(n:ℝ)+1 := H.2.2
  have hl : |ℓ|≤1 := abs_le.mpr ⟨D.hl,D.lt.le⟩
  have hp : |p|≤1 := (abs_of_pos D.hp).trans_le D.hu.le
  have hb : |ℓ*w.prevB|≤b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans ht
  have hc : |p*w.a|≤a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hx
  have h₁ : |(w.prevA+w.b)/(n+1:ℝ)|≤1 := by
    rw [abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1),div_le_one (by positivity)]
    linarith only [ha,hy,hs,abs_add_le w.prevA w.b]
  have h₂ : |(p*w.a+ℓ*w.prevB)/(n+1:ℝ)|≤1 := by
    rw [abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+1),div_le_one (by positivity)]
    exact (abs_add_le ..).trans ((add_le_add hc hb).trans ha)
  refine ⟨h₁,h₂,?_⟩
  simp only [update,Nat.cast_add,Nat.cast_one]
  apply le_trans (b:=1+b+a)
  · exact add_le_add (max_le ((abs_add_le ..).trans (add_le_add h₁ hs))
      ((abs_add_le ..).trans (add_le_add h₂ hb))) le_rfl
  linarith
end Coeff

def seq (p ℓ x y : ℝ) : ℕ → Coeff
  | 0 => Coeff.initial x y
  | n+1 => Coeff.update p ℓ n (seq p ℓ x y n)

structure First (p ℓ x y : ℝ) : Prop extends Domain p ℓ where
  left : |x|≤1
  right : |y|≤1

namespace First
variable (H : First p ℓ x y)
include H
lemma bounds (n : ℕ) : (seq p ℓ x y n).small n := by
  induction n with
  | zero => exact Coeff.start H.left H.right
  | succ n ih => exact Coeff.remain H.toDomain ih
end First

end PL01.Family.PG.Transfer.Columns
