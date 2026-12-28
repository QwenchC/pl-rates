import Family.PGTilted
import Family.PGRay
import Family.SuperBand
/-! Quadratic upper bounds on the entire long-step range; separation by multiple minimizers. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


variable {p ℓ β : ℝ} {A P : E →ₗ[ℝ] E}

def quadRate (p ℓ β : ℝ) : ℝ :=
  let k := max 0 (-ℓ)
  let b := max 0 (β-ℓ)
  max ((β+k)*(1-β)/(β*(p-1+β+k))) (b/(b+p))

omit [CompleteSpace E] in
theorem Quad.long [FiniteDimensional ℝ E] (J : Quad A P p ℓ β)
    (hp : 1 ≤ p) (ht : 0 < β) (hb : β < 1) (x y : E) (step : P (x-y)=A x) :
    ⟪A y,y⟫ ≤ (quadRate p ℓ β)^2*⟪A x,x⟫ := by
  let q := quadRate p ℓ β
  let k := max 0 (-ℓ)
  have hk : 0 ≤ k := le_max_left _ _
  have hl : -k ≤ ℓ := neg_le.mp (le_max_right 0 (-ℓ))
  have hp' := zero_lt_one.trans_le hp
  have he : (β+k)*(1-β)/(β*(p-1+β+k)) ≤ q := le_max_left _ _
  have hq : 0 < q := lt_of_lt_of_le
    (div_pos (mul_pos (by positivity) (sub_pos.mpr hb))
      (by have := sub_nonneg.mpr hp;positivity)) he
  rcases lt_or_ge ℓ β with hw|hw
  · apply J.bound_super hp' ht hb.le hw hk hl hp he _ x y step
    simp only [q,quadRate,max_eq_right (sub_pos.mpr hw).le]
    exact le_max_right _ _
  let c := max 0 (β-q*p)
  have hv : c < β := max_lt ht (sub_lt_self _ (by positivity))
  have h0 : 0 ≤ c := le_max_left _ _
  have h1 : β-q*p ≤ c := le_max_right _ _
  have J' : Quad A P p c β := by
    refine { J with lo := fun z => (J.lo z).trans ?_ }
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hv,hw]) (sq_nonneg _)) _
  apply J'.bound_super hp' ht hb.le hv hk (by linarith only [hk,h0]) hp he _ x y step
  rw [div_le_iff₀ (show 0 < β-c+p by linarith)]
  linarith only [h1,mul_pos hq (sub_pos.mpr hv)]

theorem plateau_gap (hp : 1 < p) (ht : 0 < β) (hb : β ≤ 1/2) :
    ∃ J : Split R2, J.Data p 0 ∧ ¬J.Unique ∧ ∃ x y, J.Update β x y ∧ 0 < J.F x ∧
      (∀ (D : Split E), D.Data p 0 → D.Unique → ∀ u v, D.Update β u v →
        D.F v*J.F x ≤ ((1-β)/(p-(1-β)))^2*D.F u*J.F x ∧
        (0 < D.F u → D.F v*J.F x < J.F y*D.F u)) ∧
      (∀ [FiniteDimensional ℝ E] (A P : E →ₗ[ℝ] E), Quad A P p 0 β →
        ∀ u v, P (u-v)=A u → 0 < ⟪A u,u⟫ → ⟪A v,v⟫*J.F x < J.F y*⟪A u,u⟫) := by
  have ha : β < 1 := by linarith
  obtain ⟨J,H,U,x,y,hx,hp',_,he⟩ := plateau_exists hp ht ha
  refine ⟨J,H,U,x,y,hx,hp',?_,?_⟩
  · intro D hd hu u v hv
    have h := mul_le_mul_of_nonneg_right
      (hv.largePL hd hu zero_le_one (by linarith) (by linarith)) hp'.le
    refine ⟨h,fun hu' => h.trans_lt ?_⟩
    rw [mul_right_comm _ (D.F u)]
    exact mul_lt_mul_of_pos_right he hu'
  · intro _ A P M u v hv h0
    have hp1 : 0 < p-(1-β) := by linarith
    have hp2 : 0 < β+p := by linarith
    have key : β/(β+p) ≤ (1-β)/(p-(1-β)) := by
      rw [div_le_div_iff₀ hp2 hp1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ p by linarith)]
    have h := M.convex_exact hp.le ht ha.le u v hv
    rw [max_eq_left key] at h
    refine (mul_le_mul_of_nonneg_right h hp'.le).trans_lt ?_
    rw [mul_right_comm _ ⟪A u,u⟫]
    exact mul_lt_mul_of_pos_right he h0

#print axioms Quad.long
#print axioms plateau_gap
end PL01.Family.PG
