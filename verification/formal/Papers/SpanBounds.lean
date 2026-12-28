import Papers.ObliqueWidth
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {X Y L : ℝ}
def deficit (X Y : ℝ) := O.c*Y-X
def buffer (X Y : ℝ) := (O.c-O.C.z)*Y-(1+d/2)*O.deficit X Y
def allowance (g : ℝ) := d/2*(O.c-O.C.z)*g

lemma nearBalance (hx : O.C.z*Y ≤ X) {g : ℝ}
    (hu : O.deficit X Y ≤ (O.c-O.C.z)*g) :
    -O.allowance g ≤ O.buffer X Y := by
  unfold buffer allowance deficit at *
  linarith only [hx,mul_le_mul_of_nonneg_left hu O.hd.le]

lemma past_far (hm : 0<κ.m) (hb : 0 ≤ O.buffer X Y)
    (hl : κ'.A*(1+O.C.z^2)*Y^2 ≤ L) (hd : 0 < O.deficit X Y) :
    O.B*(O.deficit X Y)^2 < (O.c-O.C.z)^2*L := by
  have hu := O.widthPos
  have ha := κ'.Apos
  have he := O.hd
  have h : O.B < κ'.A*(1+O.C.z^2)*(1+d/2)^2 := by
    apply (O.B_lt hm).trans_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [sq_nonneg d]
  have h0 : (1+d/2)*O.deficit X Y ≤ (O.c-O.C.z)*Y := sub_nonneg.mp hb
  have h1 := pow_le_pow_left₀ (by positivity) h0 2
  rw [mul_pow,mul_pow] at h1
  linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos hd),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ'.A*(1+O.C.z^2)),
    mul_le_mul_of_nonneg_left hl (sq_nonneg (O.c-O.C.z))]

lemma past_near (hy : 0 ≤ Y) (hx : O.C.z*Y ≤ X)
    (hb : O.B*Y^2 ≤ L) (he : 0 < Y → O.C.z*Y < X)
    (hd : 0 < O.deficit X Y) :
    O.B*(O.deficit X Y)^2 < (O.c-O.C.z)^2*L := by
  have hh : 0 < Y := lt_of_le_of_ne hy (by intro h;unfold deficit at hd;rw [← h,mul_zero] at hx hd;linarith)
  have h1 : O.deficit X Y < (O.c-O.C.z)*Y := by unfold deficit;linarith only [he hh]
  have h2 := (sq_lt_sq₀ hd.le (hd.trans h1).le).mpr h1
  rw [mul_pow] at h2
  linarith only [mul_lt_mul_of_pos_left h2 O.B_pos,
    mul_le_mul_of_nonneg_left hb (sq_nonneg (O.c-O.C.z))]


lemma pairBalance {g g' L : ℝ} (hg : 0≤g) (hu : g≤g') (hl : d*g'≤L) :
    O.allowance g' ≤ O.buffer (O.chordRatio*g+O.c*L) (g+L) := by
  have hh := mul_le_mul_of_nonneg_right O.chord.le hg
  have ht := mul_le_mul_of_nonneg_left hu O.hd.le
  have hd := O.hd
  unfold allowance buffer deficit
  linarith only [mul_le_mul_of_nonneg_left ht O.widthPos.le,
    mul_le_mul_of_nonneg_left hl O.widthPos.le,
    mul_le_mul_of_nonneg_left hh (by positivity : 0≤1+d/2)]

lemma future_bound (hl : O.B*X^2≤L) (hy : O.C.z*X ≤ Y) :
    (O.σ-e*O.c)*X-(e+O.σ*O.c)*Y ≤ 0 ∨
      O.B*((O.σ-e*O.c)*X-(e+O.σ*O.c)*Y)^2 ≤ O.front^2*L := by
  rcases le_or_gt ((O.σ-e*O.c)*X-(e+O.σ*O.c)*Y) 0 with h0|h0
  · exact Or.inl h0
  right
  have h1 : (O.σ-e*O.c)*X-(e+O.σ*O.c)*Y ≤ O.front*X := by
    unfold front
    linarith only [mul_le_mul_of_nonneg_left hy (add_nonneg O.he (mul_pos O.spos O.cpos).le)]
  have h2 := pow_le_pow_left₀ h0.le h1 2
  rw [mul_pow] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 O.B_pos.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg O.front)]

end Orbit

end Relative.ScalePath
end PL01.Family
