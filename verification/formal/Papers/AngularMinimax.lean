import Papers.AngularDiagonal
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}
variable {F : Smooth E} {x y : E}

lemma exactly_zero (H : Valid p ℓ) (ξ : ℝ) :
    Attain p ℓ ξ 0 ξ := by
  obtain ⟨G,V,pl,hl,hn,h0,hs,U⟩ := (sharp (E:=Plane) H (le_refl 0) ξ).2
  have ht : costAt p ℓ ξ 0 ξ=factorSq p ℓ ξ 0 := by
    simp only [costAt,rad,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sqrt_zero,cost,zero_div,add_zero]
    split
    · rfl
    rename_i hh
    rw [negative H (not_lt.mp hh) le_rfl,amp,mul_zero,add_zero,sq_abs]
  refine ⟨G,V,⟨pl,hl,hn,h0⟩,hs,fun i => ⟨?_,ht.symm ▸ (U i).2⟩⟩
  have h := (U i).1
  rw [Step,mul_zero,zero_mul,norm_le_zero_iff] at h
  rw [ExactTurn,h,inner_zero_left,norm_zero,zero_mul]
  exact ⟨rfl,rfl⟩

lemma attain (H : Valid p ℓ) (ξ : ℝ) (hd : 0≤δ) : ∃ h, Attain p ℓ ξ δ h := by
  rcases hd.eq_or_lt with he|he
  · exact ⟨ξ,he ▸ exactly_zero H ξ⟩
  rcases le_or_gt 1 (rad ξ δ 1) with g|g
  · exact ⟨1,unit_hit H he (.inl g)⟩
  rcases H.hp'.eq_or_lt with hp|hp
  · exact ⟨1,unit_hit H he (.inr hp)⟩
  by_cases hi : Interior p ℓ
  · exact interior_hit hi he g
  exact edge_hit H hi he g hp

omit [CompleteSpace E] in
lemma reduce {g : E → E} (A : ExactTurn g ξ δ x y) : Allowed g ξ δ x y :=
  ⟨A.1,A.2.le⟩

lemma least (H : Valid p ℓ) (T : Attain p ℓ ξ δ h) :
    IsLeast (Set.range (costAt p ℓ ξ δ)) (costAt p ℓ ξ δ h) := by
  obtain ⟨G,V,U,hx,hw⟩ := T
  refine ⟨⟨h,rfl⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  apply le_of_mul_le_mul_right _ hx
  rw [← (hw 0).2]
  exact upper H U (reduce (hw 0).1) _

lemma all_steps (H : Valid p ℓ) (U : Admissible F p ℓ) (h : ℝ)
    (V : ℕ → E) (N : ℕ) (B : ∀ i<N,Allowed F.g ξ δ (V i) (V (i+1))) :
    F.f (V N) ≤ costAt p ℓ ξ δ h^N*F.f (V 0) := by
  have hn : 0≤costAt p ℓ ξ δ h := by
    unfold costAt cost
    split
    · rename_i hh
      exact factor_nonneg H (div_nonneg (rad_nn ..) hh.le) _
    exact sq_nonneg _
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (upper H U (B n (Nat.lt_succ_self n)) h).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => B i (Nat.lt_succ_of_lt hi)) hn)

theorem prescribed (H : Valid p ℓ) (ξ : ℝ) (hd : 0≤δ) :
    ∃ D, IsLeast (Set.range (costAt p ℓ ξ δ)) D ∧
      (∀ (F : Smooth E), Admissible F p ℓ → ∀ (V : ℕ → E) (N : ℕ),
        (∀ i<N,Allowed F.g ξ δ (V i) (V (i+1))) → F.f (V N)≤D^N*F.f (V 0)) ∧
      ∃ (G : Smooth Plane) (v : ℕ → Plane), Admissible G p ℓ ∧ 0<G.f (v 0) ∧
        (∀ i,ExactTurn G.g ξ δ (v i) (v (i+1))) ∧ ∀ N,G.f (v N)=D^N*G.f (v 0) := by
  obtain ⟨h,T⟩ := attain H ξ hd
  refine ⟨_,least H T,fun _ U => all_steps H U h,?_⟩
  obtain ⟨G,V,U,hx,hw⟩ := T
  refine ⟨G,V,U,hx,fun i => (hw i).1,?_⟩
  intro N
  induction N with
  | zero => simp
  | succ n ih => rw [(hw n).2,ih,pow_succ',mul_assoc]

end Relative.Angular
end PL01.Family
