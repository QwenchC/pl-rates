import Papers.ObliqueFace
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

def Move (F : Smooth E) (e : ℝ) (I : Set ℝ) (x y : E) :=
  ∃ V, ‖V-F.g x‖≤e*‖F.g x‖ ∧ (∃ t∈I,y=x-t • V) ∧ ∀ s∈I, F.f y≤F.f (x-s • V)

def Single (F : Smooth E) (e : ℝ) (I : Set ℝ) (x y : E) :=
  ∃ V, ‖V-F.g x‖≤e*‖F.g x‖ ∧ (∃ t∈I,y=x-t • V) ∧
    ∀ s∈I, F.f (x-s • V) ≤ F.f y → x-s • V=y

def Closest (F : Smooth E) (e : ℝ) (I : Set ℝ) (x y : E) :=
  ∃ V, ‖V-F.g x‖≤e*‖F.g x‖ ∧ ∃ t∈I,y=x-t • V ∧
    ∀ s∈I, F.f y≤F.f (x-s • V) ∧ (F.f (x-s • V)≤F.f y → |t|≤|s|)

lemma Single.move (S : Single F e I x y) : Move F e I x y := by
  obtain ⟨V,hv,ht,hu⟩ := S
  refine ⟨V,hv,ht,fun s hs => ?_⟩
  rcases le_total (F.f y) (F.f (x-s • V)) with h|h
  · exact h
  rw [hu _ hs h]

lemma normal (H : Valid p ℓ) (he : 0≤e) (hh : h∈I)
    (U : Admissible F p ℓ) (M : Move F e I x y) :
    F.f y≤factorSq p ℓ h e*F.f x := by
  obtain ⟨_,hv,_,hs⟩ := M
  exact line_upper H he U hv (hs h hh)

lemma upper (H : Valid p ℓ) (he : 0≤e) (hh : h∈I)
    (U : Admissible F p ℓ) (S : ∀ i<N,Move F e I (X i) (X (i+1))) :
    F.f (X N)≤factorSq p ℓ h e^N*F.f (X 0) := by
  induction N with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact (normal H he hh U (S i (Nat.lt_succ_self i))).trans
      (mul_le_mul_of_nonneg_left (ih fun j hj => S j (Nat.lt_succ_of_lt hj))
        (factor_nonneg H he h))

def All (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ e q : ℝ) (I : Set ℝ) :=
  ∃ (F : Smooth E) (X : ℕ → E), Admissible F p ℓ ∧ 0<F.f (X 0) ∧
    (∀ i, Single F e I (X i) (X (i+1))) ∧ ∀ i, F.f (X i)=q^i*F.f (X 0)

lemma strong (H : Strong F p) (hp : 0<p) (hv : ‖V-F.g x‖≤e*‖F.g x‖)
    (hh : h∈I) (hy : y=x-h • V) (ho : ⟪F.g y,V⟫=0) : Single F e I x y := by
  refine ⟨V,hv,⟨h,hh,hy⟩,fun s _ ht => ?_⟩
  have hu := H y (x-s • V)
  have he : ⟪F.g y,x-s • V-y⟫=0 := by
    rw [show x-s • V-y=(h-s) • V by rw [hy];module,real_inner_smul_right,ho,mul_zero]
  rw [he] at hu
  by_contra hn
  linarith only [hu,ht,mul_pos (half_pos hp) (sq_pos_of_ne_zero (norm_sub_pos_iff.mpr hn).ne')]

lemma single_at (O : ScalePath.Orbit κ κ' b d r h e) (D : Axes E) (hh : h∈I)
    [FiniteDimensional ℝ E] (i : ℕ)
    (hs : ∀ t : ℝ,(O.full D).f (O.point D (i+1)+t • O.reading D i)≤O.val (i+1) →
      O.point D (i+1)+t • O.reading D i=O.point D (i+1)) :
    Single (O.full D) e I (O.point D i) (O.point D (i+1)) := by
  refine ⟨O.reading D i,?_,⟨h,hh,O.next D i⟩,?_⟩
  · rw [(O.hit D i).1,O.error]
  intro t _ ht
  have heq : O.point D i-t • O.reading D i=O.point D (i+1)+(h-t) • O.reading D i := by
    rw [O.next D i];module
  rw [heq,(O.hit D (i+1)).2] at ht
  exact heq.trans (hs (h-t) ht)

end Relative.Search
end PL01.Family
