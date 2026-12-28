import Papers.LinePolicy
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h k t r a b z d q u v w η : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F : Smooth E} {x y V : E} {N : ℕ} {X : ℕ → E}

open _root_.PL01.Family.Balanced

lemma diagonal_step (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (hh : h∈I)
    (hs : h=scStep p e) (ha : (1+e)*a^2=(1-e)*b^2) :
    let G := solution H.hp H.hp'
    let B := bench p h e
    let x := pt a (b/p)
    let y := pt (-B*a) (B*(b/p))
    Single G e I x y ∧ G.f y=B^2*G.f x := by
  subst h
  let V := pt ((1+e)*a) ((1-e)*b)
  dsimp only
  refine ⟨strong (lower H.hp H.hp' le_rfl) H.hp (V:=V) ?_ hh
    (sc_displacement H he he' a b).symm ?_,by rw [value,value];ring⟩
  · rw [grad,mul_div_cancel₀ _ H.hp.ne']
    apply le_of_sq_le_sq _ (mul_nonneg he (norm_nonneg _))
    rw [show V-pt a b=pt (e*a) (-e*b) by unfold V pt;module,
      mul_pow,pt,pt,axes_sq axes.en axes.un axes.eu,axes_sq axes.en axes.un axes.eu]
    exact le_of_eq (by ring)
  rw [grad,mul_left_comm p _ (b/p),mul_div_cancel₀ _ H.hp.ne']
  unfold V
  rw [pt,pt,axes_inner axes.en axes.un axes.eu]
  linear_combination -(bench p (scStep p e) e)*ha

lemma diagonal (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (hh : h∈I) (hs : h=scStep p e) :
    All Plane p ℓ e ((bench p h e)^2) I := by
  let A := √(1-e)
  let B := √(1+e)
  let R := bench p h e
  let X := fun i : ℕ => pt ((-R)^i*A) (R^i*B/p)
  have ha : A^2=1-e := sq_sqrt (sub_nonneg.mpr he'.le)
  have hb : B^2=1+e := sq_sqrt (by positivity)
  have hu (i : ℕ) :
      Single (solution H.hp H.hp') e I (X i) (X (i+1)) ∧
      (solution H.hp H.hp').f (X (i+1))=R^2*(solution H.hp H.hp').f (X i) := by
    have hej : (1+e)*((-R)^i*A)^2=(1-e)*(R^i*B)^2 := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm i 2,pow_mul,pow_mul,neg_sq,ha,hb]
      ring
    have heq : X (i+1)=pt (-R*((-R)^i*A)) (R*(R^i*B/p)) := by
      unfold X
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc,mul_div_assoc]
    rw [heq]
    exact diagonal_step H he he' hh hs hej
  refine ⟨solution H.hp H.hp',X,adm H.hp H.hp' H.hl',?_,fun i => (hu i).1,?_⟩
  · unfold X
    rw [value,pow_zero,one_mul,ha]
    exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he') (mul_nonneg H.hp.le (sq_nonneg _))) zero_lt_two
  intro i
  induction i with
  | zero => simp
  | succ i ih => rw [(hu i).2,ih,pow_succ' _ i,mul_assoc]

lemma edge (H : Valid p ℓ) (hi : ¬Interior p ℓ) (he : 0≤e) (he' : e<1)
    (B : Best p ℓ e h) (hh : h∈I) : All Plane p ℓ e (factorSq p ℓ h e) I := by
  rw [strong_all H hi B.1.le he he'.le]
  exact diagonal H he he' hh ((unique_best H he he').unique B (edge_best H hi he he'))

end Relative.Search
end PL01.Family
