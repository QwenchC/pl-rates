import Papers.SignWeights
/-! The four matrix signs, the stronger radial endpoint and the return inequality. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
variable {q t u y m β z ℓ p k b r w e a j v x d h : ℝ}

def returnBound (q y b : ℝ) : Prop :=
  let u := (8-y)/9
  let k := max (7*q) (15*q-7)/8
  (1-q*y*u)*(1+q-b/5*q*(1-y))*(1-k) ≤ (1-q*u)*(1+q)*(1-k*y^2)

structure Target (q y ℓ : ℝ) : Prop where
  omega : 0≤Om q y ℓ ℓ
  j : ∀ m∈Icc q 1, 0≤Jone q y ℓ ℓ m
  h : ∀ m∈Icc q 1, 0≤Hone q y ℓ ℓ m
  hq : 5*nu q y ℓ*loss q y q≤3*Hone q y ℓ ℓ q
  h1 : 5*nu q y ℓ*((1-ℓ*q+ℓ*q*(1+y)*loss q y 1)/(1+ℓ*q*y))≤3*Hone q y ℓ ℓ 1
  back : ∀ b, Side y b → returnBound q y b

lemma affine_sign {F : ℝ → ℝ} (hq : q<1) (h : 0≤F q) (h' : 0≤F 1)
    (hm : m∈Icc q 1) (e : (1-q)*F m=(1-m)*F q+(m-q)*F 1) : 0≤F m := by
  exact nonneg_of_mul_nonneg_right
    (e.symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hm.2) h)
      (mul_nonneg (sub_nonneg.mpr hm.1) h')) (sub_pos.mpr hq)

lemma Zone.return_sign (D : Zone q y ℓ) (hb : Side y b) : returnBound q y b := by
  have h := (D.unscaled hb).nback
  unfold back at h
  unfold returnBound
  dsimp only
  linarith only [h]

theorem polynomial_signs (D : Zone q y ℓ) : Target q y ℓ := by
  obtain ⟨b,hb⟩ : ∃ b, Side y b := by
    rcases le_total y 0 with h|h
    · exact ⟨5,Or.inl ⟨h,rfl⟩⟩
    exact ⟨3,Or.inr ⟨h,rfl⟩⟩
  have s := D.unscaled hb
  have hn : 0<nu q y ℓ := D.npos
  have hw := D.wpos
  have hk := D.kpos
  have hl := D.lpos
  have he : N q y ℓ 1=nu q y ℓ := rfl
  constructor
  · rw [D.osign]
    exact div_nonneg s.nC (by positivity)
  · intro m hm
    rw [D.jsign]
    refine div_nonneg (affine_sign D.hu s.nJq s.nJr hm ?_) (by positivity)
    unfold J slope;ring
  · intro m hm
    rw [D.hsign]
    refine div_nonneg (affine_sign D.hu s.nHq s.nHr hm ?_) (by positivity)
    unfold H J slope;ring
  · have h := s.nedge
    rw [edge,he] at h
    rw [D.hsign,D.lsign]
    field_simp
    apply le_of_mul_le_mul_right _ hk
    linarith only [h]
  · have h := s.ntip
    rw [tip,he] at h
    rw [D.hsign,D.rsig]
    field_simp
    apply le_of_mul_le_mul_right _ hk
    linarith only [h]
  exact fun _ e => D.return_sign e
end PL01.Family.PG.Polys
