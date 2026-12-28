import Papers.BlockModel
/-! Norm of the gradient at the exact saddle iterate. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}


open _root_.PL01.Family.Balanced
lemma edge_energy (H : Valid p ℓ) (he : 0≤e) (he' : e<1) :
    ∃ (x v : Plane) (η : ℝ), let G := solution H.hp H.hp'
      let a := scStep p e
      let r := (bench p a e)^2
      Wall G p ℓ e a r η x v ∧ ‖G.g (x-a • v)‖^2=r*‖G.g x‖^2 := by
  let a := √(1-e)
  let b := √(1+e)
  have ha : a^2=1-e := sq_sqrt (sub_nonneg.mpr he'.le)
  have hb : b^2=1+e := sq_sqrt (by positivity)
  have hd := sc_directions H he ha hb
  dsimp only
  let x := pt a (b/p)
  let v := pt ((1+e)*a) ((1-e)*b)
  let G := solution H.hp H.hp'
  let s := scStep p e
  let r := bench p s e
  have hp : 0<G.f x := by
    unfold G x
    rw [Balanced.value,ha]
    exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr he')
      (mul_nonneg H.hp.le (sq_nonneg _))) zero_lt_two
  have hv : G.f (x-s • v)=r^2*G.f x := by
    dsimp [G,x,s,v,r]
    rw [sc_displacement H he he',Balanced.value,Balanced.value]
    ring
  have ht : ⟪G.g (x-s • v),v⟫=0 := by
    dsimp [G,x,s,v]
    rw [sc_displacement H he he',grad,mul_left_comm p _ (b/p),mul_div_cancel₀ _ H.hp.ne',
      pt,pt,axes_inner axes.en axes.un axes.eu]
    linear_combination -(bench p (scStep p e) e)*(1+e)*ha+(bench p (scStep p e) e)*(1-e)*hb
  obtain ⟨η,t⟩ := make_wall (adm H.hp H.hp' H.hl') hp hd.1 hd.2 hv ht
    (lower H.hp H.hp' le_rfl)
  refine ⟨x,v,η,t,?_⟩
  unfold x v
  rw [sc_displacement H he he',grad,grad,pt,pt,axes_sq axes.en axes.un axes.eu,
    axes_sq axes.en axes.un axes.eu]
  ring

lemma best_energy (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (G : Smooth Plane) (x v : Plane) (η : ℝ),
      Wall G p ℓ e h (factorSq p ℓ h e) η x v ∧
      ‖G.g (x-h • v)‖^2=factorSq p ℓ h e*‖G.g x‖^2 := by
  by_cases hi : Interior p ℓ
  · obtain ⟨z,_,A⟩ := (best_iff_aligned hi he he').mp B
    obtain ⟨G,x,y,J⟩ := A.touch he he'
    let r := amplitude p ℓ h e
    let v := G.g x-(e/r) • G.g y
    have hy (t : ℝ) : x-t • v=
        y+((e*(t-h)/r) • G.g y-(t-h) • G.g x) := by
      calc
        _ = (x-h • G.g x+(h*e/r) • G.g y)+
            ((e*(t-h)/r) • G.g y-(t-h) • G.g x) := by
          unfold v
          simp only [div_eq_mul_inv]
          module
        _ = _ := by rw [← J.update]
    have hr := J.scale
    have heq : x-h • v=y := by simp only [hy h,sub_self,mul_zero,zero_div,zero_smul,add_zero]
    rw [← sq_amplitude H he h]
    refine ⟨G,x,v,_,⟨J.ad,J.start,?_,?_,J.energy,?_,?_,?_,?_⟩,?_⟩
    · unfold v r
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg he hr.le),J.lengths,← mul_assoc,div_mul_cancel₀ _ hr.ne']
    · unfold v r
      rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,J.lengths,
        real_inner_smul_right,real_inner_comm,J.angle]
      field_simp
      ring
    · rw [heq,J.value]
    · rw [heq]
      unfold v r
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,J.lengths,J.angle]
      field_simp
      ring
    · rw [heq]
      exact J.strong
    · intro t
      rw [hy t]
      apply le_trans _ (J.test _ _)
      exact le_of_eq (by unfold minor;ring)
    rw [heq,J.lengths,mul_pow]
  have ht := (unique_best H he he').unique B (edge_best H hi he he')
  rw [strong_all H hi B.1.le he he'.le,ht]
  obtain ⟨x,v,η,W⟩ := edge_energy H he he'
  exact ⟨_,x,v,η,W⟩

end PL01.Family.Relative.OneQuery.Haar
