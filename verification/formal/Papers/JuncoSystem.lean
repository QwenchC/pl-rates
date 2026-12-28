import Papers.JuncoSums
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

def left (p ℓ x y : ℝ) := value (fun i => (seq p ℓ x y i).s)
def right (p ℓ x y : ℝ) := value (fun i => (seq p ℓ x y i).v)

namespace First
variable (H : First p ℓ x y)
local notation "U" => seq p ℓ x y
local notation "S" => fun n => Coeff.s (seq p ℓ x y n)
local notation "F" => fun n => Coeff.v (seq p ℓ x y n)
local notation "A" => fun n => Coeff.a (seq p ℓ x y n)
local notation "G" => fun n => Coeff.b (seq p ℓ x y n)
local notation "J" => fun n => Coeff.prevA (seq p ℓ x y n)
local notation "K" => fun n => Coeff.prevB (seq p ℓ x y n)

include H

lemma left_deriv (hz : |z|<1) :
    HasDerivAt (Columns.left p ℓ x y)
      (z*(Columns.left p ℓ x y z/(1-z^2))+Columns.right p ℓ x y z/(1-ℓ*z^2)) z := by
  have hd := differentiate (f:=S) (fun i => (H.bounds i).1) hz
  have he : derived S=(fun i => 1*(U i).prevA+1*(U i).b) := by
    ext i
    simp only [derived,seq,Coeff.update,one_mul]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨_,hb,hc,_⟩ := H.all_aux hz
  obtain ⟨hj,_,ha,hg⟩ := H.columns hz
  rw [he,joined (f:=J) (g:=G) 1 1 hc hb,one_mul,one_mul,hj,ha,hg] at hd
  exact hd

lemma right_deriv (hz : |z|<1) :
    HasDerivAt (Columns.right p ℓ x y)
      (p*(Columns.left p ℓ x y z/(1-z^2))+ℓ*(z*(Columns.right p ℓ x y z/(1-ℓ*z^2)))) z := by
  have hd := differentiate (f:=F) (fun i => (H.bounds i).2.1) hz
  have he : derived F=(fun i => p*(U i).a+ℓ*(U i).prevB) := by
    ext i
    simp only [derived,seq,Coeff.update]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨ha,_,_,hd'⟩ := H.all_aux hz
  obtain ⟨_,hk,h₁,h₂⟩ := H.columns hz
  rw [he,joined (f:=A) (g:=K) p ℓ ha hd',hk,h₁,h₂] at hd
  exact hd

lemma solves : Run p ℓ (fun t => W t*Columns.left p ℓ x y t)
    (fun t => V ℓ t*Columns.right p ℓ x y t) := by
  constructor
  · intro t ht
    convert! (dw ht).mul (H.left_deriv ht) using 1
    rw [B,← ws ht,← vs H.lt ht]
    have hw := wp ht
    have hv := vp H.lt ht
    field_simp
    ring
  intro t ht
  convert! (dv H.lt ht).mul (H.right_deriv ht) using 1
  rw [C,← ws ht,← vs H.lt ht]
  have hw := wp ht
  have hv := vp H.lt ht
  field_simp
  ring

lemma evaluated (L : Frame p ℓ) (ht : |t|<1) :
    W t*Columns.left p ℓ x y t=L.A t*x+L.B t*y ∧
    V ℓ t*Columns.right p ℓ x y t=L.C t*x+L.D t*y := by
  have he := L.formula H.solves ht
  simpa only [Columns.left,Columns.right,initial,seq,Coeff.initial,
    show W 0=1 by norm_num [W,w],show V ℓ 0=1 by norm_num [V,n],one_mul] using he
end First

end PL01.Family.PG.Transfer.Columns
