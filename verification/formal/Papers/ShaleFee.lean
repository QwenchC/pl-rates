import Papers.ShaleError
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

def axis (J : Base →ₗᵢ[ℝ] E) (i : Fin 4) := J (EuclideanSpace.single i 1)
def bill (J : Base →ₗᵢ[ℝ] E) (K : Submodule ℝ E) (ν : ℝ) (x : E) :=
  ∑' i : Fin 4, Trails.Arc.Shield.fee (ν/2) (K.starProjection (axis J i)) x

lemma proj_mem (K : Submodule ℝ E) (x : E) : K.starProjection x∈K :=
  (K.orthogonalProjectionOnto x).property

lemma axis_val (hx : x∈K) (J : Base →ₗᵢ[ℝ] E) (i : Fin 4) :
    ⟪K.starProjection (axis J i),x⟫=(project J x) i := by
  have he := sub_starProjection_mem_orthogonal (K:=K) (axis J i) x hx
  rw [inner_sub_right,real_inner_comm (axis J i) x,real_inner_comm (K.starProjection (axis J i)) x,axis,
    Lift.dual,EuclideanSpace.inner_single_left] at he
  simpa [axis] using (sub_eq_zero.mp he).symm

lemma axis_cap (K : Submodule ℝ E) (J : Base →ₗᵢ[ℝ] E) (i : Fin 4) :
    ‖K.starProjection (axis J i)‖≤3 :=
  (K.norm_starProjection_apply_le _).trans (by simp [axis])

lemma narrow_of_tiny (hx : x∈K) (hn : 0<ν)
    (h : ∀ i : Fin 4,Tiny (ν/2) (K.starProjection (axis J i)) x) :
    narrow J ν x := by
  unfold narrow
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  have hh (i : Fin 4) : ‖(project J x) i‖^2≤(ν/2*‖x‖)^2 := by
    rw [Real.norm_eq_abs,←axis_val hx J i]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hh i)).trans
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma bill_le (hx : x∈K) (hn : 0<ν) (h : ¬narrow J ν x) : 1≤bill J K ν x := by
  have h₁ := mt (narrow_of_tiny (J:=J) hx hn) h
  push Not at h₁
  obtain ⟨i,hi⟩ := h₁
  rw [bill,tsum_fintype]
  refine le_trans (by norm_num : (1:ℝ≥0∞)≤2) ?_
  exact (fee_large (half_pos hn) (axis_cap K J i) hi).trans
    (Finset.single_le_sum (f:=fun k => Trails.Arc.Shield.fee (ν/2) (K.starProjection (axis J k)) x)
      (fun _ _ => zero_le) (Finset.mem_univ _))

lemma measurable_bill (J : Base →ₗᵢ[ℝ] E) (K : Submodule ℝ E) (ν : ℝ) (x : E) :
    Measurable (fun S : free K => bill J K ν (act (S:Rot E) x)) := by
  exact Measurable.tsum (fun i => (Trails.Arc.Shield.fee_meas _ _ _).comp measurable_subtype_coe)

lemma bill_mean (J : Base →ₗᵢ[ℝ] E) (hx : x∈K) (hd : finrank ℝ K=k+2) (ν : ℝ) :
    (∫⁻ S : free K,bill J K ν (act (S:Rot E) x) ∂law (free K)) ≤
    4*allowance (ν/2) k := by
  have hm (i : Fin 4) : Measurable (fun S : free K =>
      Trails.Arc.Shield.fee (ν/2) (K.starProjection (axis J i)) (act (S:Rot E) x)) :=
    (Trails.Arc.Shield.fee_meas _ _ _).comp measurable_subtype_coe
  unfold bill
  rw [lintegral_tsum (fun i => (hm i).aemeasurable),tsum_fintype]
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    fee_free (ν/2) (proj_mem K (axis J i)) hx hd)).trans
  simp

end PL01.Family.Coin.Noise.OracleGame.Hidden
