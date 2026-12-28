import Papers.CairnLeft
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
open Trails Interp
variable {F : Smooth Hidden.Base} {G : Aim D}

def Masks (G : Aim D) (s : ℝ) (C U : Base) :=
  |⟪C,U⟫|<((D.S.c+G.ξ)*s^2)*‖C‖*‖U‖

lemma Masks.remove {C : Base} (h : Masks G s C U) :
    ∃ v : Base, ⟪C,v⟫=0 ∧ ‖v-U‖<(D.S.c+G.ξ)*s^2*‖U‖ := by
  have hn : C≠0 := by
    rintro rfl
    simp [Masks] at h
  have hp := norm_pos_iff.mpr hn
  refine ⟨U-(⟪C,U⟫/‖C‖^2) • C,?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (sq_pos_of_pos hp).ne',sub_self]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_pos (sq_pos_of_pos hp),div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hp)]
  unfold Masks at h
  linarith only [mul_lt_mul_of_pos_right h hp]

def Covers (G : Aim D) (s : ℝ) := ∀ l ρ,D.Run G.γ s l ρ →
    ∃ w∈G.box.arena,Masks G s (barrier G.γ s w.1 w.2) (D.reply G.γ s ρ)

lemma Covers.every (H : Covers G s) (h : G.Ready δ s) (hp : 0<D.amplitude G.γ s)
    (u : Solution (G.cloud δ s) F) (l : ℝ) :
    ∃ Y : Base,F.g (δ • l • e₀)= -(δ • Y) ∧
      ∃ w∈G.box.arena,Masks G s (barrier G.γ s w.1 w.2) Y := by
  rcases le_or_gt 0 l with hl|hl
  · obtain ⟨ρ,hρ⟩ := D.run G.γ s hl
    exact ⟨_,G.read (h _ _ hρ) hρ u,H _ _ hρ⟩
  obtain ⟨ρ,hρ⟩ := D.run G.γ s (show (0:ℝ)≤0 from le_rfl)
  obtain ⟨w,hw,hm⟩ := H _ _ hρ
  refine ⟨_,Aim.left_read h hp u hl.le,w,hw,?_⟩
  have hu := hρ.position
  rw [zero_mul] at hu
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hu.antisymm (sq_nonneg _))))
  rw [Deck.lift,zero_smul,zero_add] at he
  rw [he] at hm
  rw [Masks,inner_sub_right,real_inner_smul_right,out_axis,mul_zero,sub_zero]
  have := G.positive
  exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (D.wide hp hl.le) (by positivity))

lemma Covers.output (H : Covers G s) (h : G.Ready δ s) (hp : 0<D.amplitude G.γ s)
    (hd : 0<δ) (u : Solution (G.cloud δ s) F) (t : ℝ) :
    ∃ B,allowed F (δ • D.startPoint G.γ s) t B ((D.S.c+G.ξ)*s^2) ∧
      protects F (δ • D.startPoint G.γ s) B (1-δ^2*G.J₀ s) := by
  let l := t*D.amplitude G.γ s
  have ht : t • δ • D.startPoint G.γ s=δ • l • e₀ := by unfold startPoint l;module
  obtain ⟨Y,hy,w,hw,hm⟩ := H.every h hp u l
  obtain ⟨v,hv,he⟩ := hm.remove
  refine ⟨δ • (l • e₀+v),?_,?_⟩
  · rw [allowed,ht,hy,sub_neg_eq_add,←smul_add,←smul_sub,add_sub_add_left_eq_sub,
      norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact (mul_lt_mul_of_pos_left he hd).trans_eq (by ring)
  intro y hY
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hY
  apply u.out (C:=barrier G.γ s w.1 w.2) (Or.inr (Or.inr ⟨w,hw,rfl⟩))
  simp only [startPoint,inner_add_right,real_inner_smul_right,out_axis,hv,mul_zero,add_zero]

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
