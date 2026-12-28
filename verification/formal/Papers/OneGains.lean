import Papers.BlockHidden
/-! Paper V, eq:gains. Sharp order of the improvement for a measurable private seed. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open _root_.PL01.Family.Lift
variable {m n : ℕ} {p ℓ e Q r s h η : ℝ} {D : Smooth Plane} {v U Y : Plane}


def W (d : ℕ) (p ℓ e : ℝ) := value (Space d) p ℓ e

lemma W_le (H : Valid p ℓ) (he : 0≤e) (d : ℕ) (h : ℝ) :
    W d p ℓ e ≤ factorSq p ℓ h e := csInf_le (finite_below _ _ _ _) (immediate _ H he h)

theorem gains (H : Valid p ℓ) (hp : p<1) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (D : Smooth Plane) (v : Plane), Anchor D v (-(h • v)) p ℓ e (factorSq p ℓ h e) ∧
    ∀ (d : ℕ), 0 < d →
      bonus p ℓ h e/(d:ℝ) ≤ factorSq p ℓ h e-W d p ℓ e ∧
      ∀ m n, 2 < m → 2 < n → 2+m+n ≤ d →
        factorSq p ℓ h e-W d p ℓ e ≤ limitFee m n p e (‖D.g 0‖^2/2) (factorSq p ℓ h e) := by
  obtain ⟨D,v,L⟩ := get_anchor H he he' B
  exact ⟨D,v,L,fun d hd => ⟨left_gain H hp he he' B hd (EuclideanSpace.basisFun (Fin d) ℝ),
    fun _ _ hm hn hd' => right_gain H he hp L hm hn (by simpa [Space] using hd')⟩⟩

theorem rate_upper (H : Valid p ℓ) (hp : p<1) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 18 ≤ d → factorSq p ℓ h e-W d p ℓ e ≤ C/(d:ℝ) := by
  obtain ⟨D,v,L,all⟩ := gains H hp he he' B
  let Q := factorSq p ℓ h e
  let a := 2*(‖D.g 0‖^2/2)*Q/(p*(1-p)^2)
  let b := (2+e)^2+(1+p+e)^2
  have hQ : 0 ≤ Q := by unfold Q;rw [← sq_amplitude H he h];exact sq_nonneg _
  have hx : 0 ≤ a*b := by unfold a b;have := H.hp; positivity
  refine ⟨6*(a*b)+1,by positivity,fun d hd => ?_⟩
  let k := d/3
  have hk : 2 < k := by unfold k;omega
  have hz : 2+k+k ≤ d := by unfold k;omega
  have hu : d+6*2 ≤ 6*k := by unfold k;omega
  have hk' : 2 < (k:ℝ) := by exact_mod_cast hk
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hj : (d:ℝ) ≤ 6*((k:ℝ)-2) := by
    have hu' : (d:ℝ)+6*2 ≤ 6*(k:ℝ) := by exact_mod_cast hu
    linarith
  apply ((all d (by omega)).2 k k hk hk hz).trans
  change a*((2+e)^2/((k:ℝ)-2)+(1+p+e)^2/((k:ℝ)-2)) ≤ _
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by linarith) hd']
  change a*b*d ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hj hx,hk']

theorem order (H : Valid p ℓ) (hp : p<1) (he : 0<e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 18 ≤ d →
      c/(d:ℝ) ≤ factorSq p ℓ h e-W d p ℓ e ∧ factorSq p ℓ h e-W d p ℓ e ≤ C/(d:ℝ) := by
  obtain ⟨C,hC,h⟩ := rate_upper H hp he.le he' B
  refine ⟨_,C,(bonus_size H hp he he' B).1,hC,fun d hd => ⟨?_,h d hd⟩⟩
  exact left_gain H hp he.le he' B (show 0<d by omega) (EuclideanSpace.basisFun (Fin d) ℝ)

theorem supremum (H : Valid p ℓ) (hp : p<1) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    IsLUB {r | ∃ d : ℕ, 0<d ∧ r=W d p ℓ e} (factorSq p ℓ h e) := by
  obtain ⟨C,_,hc⟩ := rate_upper H hp he he' B
  constructor
  · rintro _ ⟨d,_,rfl⟩
    exact W_le H he d h
  intro r hr
  by_contra! h0
  obtain ⟨j,hj⟩ := exists_nat_gt (C/(factorSq p ℓ h e-r))
  let d := j+18
  have hd : 18 ≤ d := by unfold d;omega
  have hx := hr (show W d p ℓ e ∈ {z | ∃ k : ℕ, 0<k ∧ z=W k p ℓ e} from ⟨d,by omega,rfl⟩)
  have h1 : C/(factorSq p ℓ h e-r) < (d:ℝ) := hj.trans_le (by exact_mod_cast (show j ≤ d by unfold d;omega))
  have h2 := (div_lt_iff₀ (sub_pos.mpr h0)).mp h1
  have h3 := (le_div_iff₀ (show 0 < (d:ℝ) by exact_mod_cast (show 0 < d by omega))).mp (hc d hd)
  nlinarith only [h2,h3,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg d)]

end PL01.Family.Relative.OneQuery.Haar
