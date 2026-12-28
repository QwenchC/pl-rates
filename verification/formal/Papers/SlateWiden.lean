import Papers.SlateBounds
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def Grid.inflate (A : Grid) (X E : Jet) (b : ℕ) : Jet :=
  ⟨X.p,X.g,X.err+A.total E*A.unit/b+1,X.ok && E.ok && decide (0<b)⟩
def Grid.quot (A : Grid) (X Y E : Jet) :=
  A.inflate E (A.sub X (A.mul Y E)) (A.lower Y)

lemma Grid.unitC (A : Grid) : (A.unit:ℂ)≠0 := by exact_mod_cast A.up.ne'
lemma cast_upper (u b : ℕ) (hb : 0<b) : (u:ℝ)≤((u/b+1:ℕ):ℝ)*b := by
  exact_mod_cast (show u≤(u/b+1)*b by rw [mul_comm];exact (Nat.lt_mul_div_succ u hb).le)
lemma Encloses.inflate {E : Jet} {l : ℕ} (H : Encloses A z U X f)
    (hE : Encloses A z U E g) (hd : Domain A z U) (hb : 0<l)
    (h : (l:ℝ)*‖α-f‖≤A.unit*‖g‖) : Encloses A z U (A.inflate X E l) α := by
  obtain ⟨F,G,hs,he⟩ := H
  refine ⟨F,G,⟨hs.val,hs.lin⟩,?_⟩
  have hz := cast_upper (A.total E*A.unit) l hb
  rw [Nat.cast_mul] at hz
  have hh : ‖(A.unit:ℂ)*(α-f)‖≤((A.total E*A.unit/l+1:ℕ):ℝ) := by
    rw [norm_mul,Complex.norm_natCast]
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : (0:ℝ)<l)
    apply le_trans _ hz
    rw [mul_assoc, mul_comm ‖α-f‖, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.trans (hE.bound hd)) A.up_real.le
  rw [show (A.unit:ℂ)*α-model A F G z U=
    (A.unit*f-model A F G z U)+A.unit*(α-f) by ring,Grid.inflate]
  change _≤((X.err+A.total E*A.unit/l+1:ℕ):ℝ)
  rw [Nat.add_assoc,Nat.cast_add]
  exact (norm_add_le ..).trans (add_le_add he hh)

lemma Valid.ideal (H : Valid A X F G) (z : ℂ) (U : ℕ → ℂ) :
    Encloses A z U X (model A F G z U/A.unit) := by
  refine ⟨F,G,H,?_⟩
  rw [mul_div_cancel₀ _ A.unitC,sub_self,norm_zero]
  positivity

lemma Correct.quot (S : A.Small) (hd : Domain A z U) (hx : Correct A z U X f)
    (hy : Correct A z U Y g) (hc : Correct A z U Z γ) :
    Correct A z U (A.quot X Y Z) (f/g) := by
  intro he
  have h := he
  simp only [Grid.quot,Grid.inflate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hm⟩,hl⟩ := h
  have hR := hx.sub (Correct.mul S hd hy hc) hm
  have hg : Y.ok=true := by
    simp only [Grid.sub,Grid.mul,Bool.and_eq_true] at hm
    exact hm.1.1.2.1.1.1
  have hn := (hy hg).ne_zero S hd hl
  refine (hc hz).inflate hR hd hl ?_
  apply (mul_le_mul_of_nonneg_right ((hy hg).lower S hd) (norm_nonneg _)).trans
  rw [mul_assoc,← norm_mul,mul_sub,mul_div_cancel₀ _ hn]

end PL01.Family.TwoQuery.Slate
