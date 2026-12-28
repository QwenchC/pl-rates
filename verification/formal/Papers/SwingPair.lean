import Papers.SwingArc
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

variable {i j : ℕ} {u : E × ℝ}

def liftY (i : ℕ) := (r+e*d)/r*O.mag i
def longY (i : ℕ) := (d+e*r)*O.mag i
lemma y_pos (i : ℕ) : 0<O.liftY i := mul_pos (div_pos O.β_pos O.C.rpos) (O.magPos i)
lemma y_next (i : ℕ) : O.liftY (i+1)=(r+e*d)*O.mag i := by
  rw [liftY,O.magSucc,← mul_assoc,div_mul_cancel₀ _ O.C.rpos.ne']
lemma y_dec (i : ℕ) : O.liftY (i+1)≤O.liftY i := by
  rw [liftY,liftY,O.magSucc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (O.magPos i).le O.C.rlt.le)
    (div_pos O.β_pos O.C.rpos).le
lemma y_length (i : ℕ) : d*O.liftY i≤O.longY i := by
  rw [liftY,longY,← mul_assoc,← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (O.magPos i).le
  rw [div_le_iff₀ O.C.rpos]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ O.hd.le O.gap.le 2) O.he]

lemma x_pair (i : ℕ) (p : E) :
    O.X D (i+2) p=O.X D i p+(O.chordRatio*O.liftY (i+2)+O.c*O.longY i) := by
  rw [(O.twice D i p).1,y_next,longY,← mul_assoc O.chordRatio,
    ← mul_assoc O.c,c,chordRatio,div_mul_cancel₀ _ O.α_pos.ne',div_mul_cancel₀ _ O.β_pos.ne']
  ring
lemma y_pair (i : ℕ) (p : E) :
    O.Y D (i+2) p=O.Y D i p+(O.liftY (i+2)+O.longY i) := by
  rw [(O.twice D i p).2,y_next,longY];ring

lemma δPair (i : ℕ) (p : E) :
    O.δ D (i+2) p=O.δ D i p+(O.c-O.chordRatio)*O.liftY (i+2) := by
  rw [δ,δ,deficit,deficit,x_pair,y_pair];ring

lemma δMono (i : ℕ) (p : E) : O.δ D i p ≤ O.δ D (i+2) p := by
  rw [O.δPair]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr O.wide.le) (O.y_pos _).le)

lemma tiltPair (i : ℕ) (p : E) :
    O.credit D i p+O.allowance (O.liftY i) ≤ O.credit D (i+2) p := by
  have hh := O.pairBalance (O.y_pos (i+2)).le ((O.y_dec _).trans (O.y_dec i)) (O.y_length i)
  unfold credit buffer deficit
  rw [x_pair,y_pair]
  unfold buffer deficit at hh
  linarith only [hh]

lemma δArc (hu : u∈(O.C.chain D).block i) : O.δ D i u.1 ≤ 0 := by
  obtain ⟨t,ht,hx,hy⟩ := O.onChart D hu
  rw [δ,deficit,hx,hy]
  linarith only [O.secant (O.C.basis D i) (pow_pos O.C.rpos i) ht]

lemma δEnd (i : ℕ) : O.δ D i (O.C.basePt D (i+1))=0 := by
  rw [O.step_balance,X,Y,sub_self,inner_zero_left,inner_zero_left,mul_zero,mul_zero,add_zero]

lemma both (hu : u∈(O.C.chain D).block i) :
    O.X D i u.1≤0 ∧ O.Y D i u.1≤0 ∧ O.Y D (i+1) u.1≤O.liftY (i+1) := by
  obtain ⟨t,ht,hx,hy⟩ := O.onChart D hu
  have h0 := (O.ends (O.C.basis D i) (pow_pos O.C.rpos _) ht).1
  have hh := O.fBend (O.C.basis D i) (pow_pos O.C.rpos _) ht
  have h1 : O.X D i u.1 ≤ 0 := by
    rw [hx,neg_nonpos]
    linarith only [hh,mul_nonneg O.hz.le h0,
      mul_nonneg (O.curv_pos (pow_pos O.C.rpos i)).le (sq_nonneg (O.ξ (O.C.basis D i) (r^i) t))]
  have h2 : O.Y D i u.1≤0 := by rw [hy];exact neg_nonpos.mpr h0
  exact ⟨h1,h2,by rw [(O.exchange D i u.1).2,O.y_next]
                  exact add_le_of_nonpos_left (add_nonpos (mul_nonpos_of_nonneg_of_nonpos O.spos.le h1)
                    (mul_nonpos_of_nonneg_of_nonpos O.he h2))⟩

end Orbit

end Relative.ScalePath
end PL01.Family
