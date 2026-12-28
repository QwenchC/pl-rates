import Papers.MeanSlab
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

def tension (M : Menu) (i : ℚ) := (M.row i).l+(1+(i:ℝ))*(M.row i).e
def recession (M : Menu) := a*X^2*(M.x-M.c)

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma tension_nn (hi : 0< i) : 0≤ tension M i := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  exact add_nonneg (F.rows i hi).1 (mul_nonneg (by positivity) (F.rows i hi).2.2)

lemma telescope (hi : 0< i) (hj : 0<j) :
    ((M.row i).r-(M.row j).r)^2≤((j:ℝ)-i)*(tension M i-tension M j) := by
  have h₁ := F.margin hj (M.mem hi)
  have h₂ := F.margin hi (M.mem hj)
  simp only [tension,slack,Menu.label,idx,height,radius,price] at h₁ h₂ ⊢
  linear_combination h₁+h₂

lemma late (he : 0<ε) : ∃ i : ℚ,0< i ∧ ∀ j : ℚ,0<j →
    tension M i-tension M j<ε := by
  let S := tension M '' Ioi (0:ℚ)
  have hn : S.Nonempty := ⟨_,1,mem_Ioi.mpr zero_lt_one,rfl⟩
  have hl : BddBelow S := ⟨0,by rintro _ ⟨k,hk,rfl⟩;exact F.tension_nn hk⟩
  obtain ⟨_,⟨i,hi,rfl⟩,hv⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
  refine ⟨i,hi,fun j hj => ?_⟩
  have hh : sInf S≤ tension M j := csInf_le hl ⟨_,hj,rfl⟩
  linarith only [hh,hv]

/-- This affine estimate is uniform on the original infinite set of labels. -/
lemma variance (he : 0<ε) :
    ∃ L : ℝ,0≤L ∧ ∀ p∈M.all,radius p^2 ≤ ε*idx p+L := by
  obtain ⟨i,hi,h⟩ := F.late (half_pos he)
  have hv : 0<(i:ℝ) := by exact_mod_cast hi
  have hc := F.compact_labels hv.le
  obtain ⟨p,_,hp⟩ := hc.exists_isMaxOn (f:=fun p => radius p^2)
    ⟨_,Or.inl F.star⟩ (by fun_prop)
  have hu : (M.row i).r^2≤radius p^2 := hp (show M.label i∈M.points (i:ℝ) from
    Or.inr (subset_closure ⟨_,⟨hi,le_rfl⟩,rfl⟩))
  refine ⟨2*radius p^2,by positivity,fun q hq => ?_⟩
  have hk := mul_nonneg he.le (F.nn hq)
  by_cases hx : idx q≤ i
  · have hm : q∈M.points (i:ℝ) := by
      rcases hq with z|⟨j,hj,rfl⟩
      · exact Or.inl z
      exact Or.inr (subset_closure ⟨j,⟨hj,hx⟩,rfl⟩)
    have hv' : radius q^2 ≤ radius p^2 := hp hm
    linarith only [hk,hv',sq_nonneg (radius p)]
  rcases hq with z|⟨j,hj,rfl⟩
  · exact False.elim (hx ((F.zero _ z).trans_le hv.le))
  have hpos : (i:ℝ)<j := lt_of_not_ge hx
  have hh := (F.telescope hi hj).trans
    (mul_le_mul_of_nonneg_left (h j hj).le (sub_nonneg.mpr hpos.le))
  change (M.row j).r^2≤ε*(j:ℝ)+2*radius p^2
  linarith only [hu,hh,sq_nonneg (2*(M.row i).r-(M.row j).r),mul_nonneg hv.le he.le]

lemma nonpos : recession M≤0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ap.le (sq_nonneg _)) (sub_nonpos.mpr F.x)

lemma target_band (hx : 0≤x) :
    recession M*x ≤ M.target x ∧ M.target x≤recession M*x+a*X*M.c*Y := by
  have hl : x*X≤√(Y^2+x^2*X^2) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity),mul_pow]
    linarith only [sq_nonneg Y]
  have hu : √(Y^2+x^2*X^2)≤Y+x*X := by
    have hy := yp
    have hw := xp
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith only [mul_nonneg hy.le (mul_nonneg hx hw.le)]⟩
  have ha := ap
  have hn := xp
  have hc := F.c
  rw [Menu.target,recession]
  constructor
  · linear_combination a*X*M.c*hu
  linear_combination a*X*M.c*hl
end Prepared

end PL01.Family.Coin.Noise.Mean
