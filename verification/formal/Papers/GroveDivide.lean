import Papers.GroveCenter
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
def inflate (A : Grid) (X E : Box) (b : ℕ) : Box :=
  ⟨X.word,X.err+total A E*A.unit/b+1,X.ok && E.ok && decide (0<b)⟩
def quot (A : Grid) (X Y E : Box) :=
  inflate A E (sub A X (mul A Y E)) (lower A Y)

lemma Fits.inflate {E : Box} {l : ℕ} (H : Fits A z x X f)
    (hE : Fits A z x E g) (hd : Context A z x) (hb : 0<l)
    (h : (l:ℝ)*‖α-f‖≤A.unit*‖g‖) : Fits A z x (inflate A X E l) α := by
  obtain ⟨F,hs,he⟩ := H
  refine ⟨F,hs,?_⟩
  have hz := cast_upper (total A E*A.unit) l hb
  rw [Nat.cast_mul] at hz
  have hh : ‖(A.unit:ℂ)*(α-f)‖≤((total A E*A.unit/l+1:ℕ):ℝ) := by
    rw [norm_mul,Complex.norm_natCast]
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hb : (0:ℝ)<l)
    apply le_trans _ hz
    rw [mul_assoc, mul_comm ‖α-f‖, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.trans (hE.bound hd)) A.up_real.le
  rw [show (A.unit:ℂ)*α-value A F z x=
    (A.unit*f-value A F z x)+A.unit*(α-f) by ring,Plane.inflate]
  change _≤((X.err+total A E*A.unit/l+1:ℕ):ℝ)
  rw [Nat.add_assoc,Nat.cast_add]
  exact (norm_add_le ..).trans (add_le_add he hh)

lemma Safe.quot (hd : Context A z x) (hx : Safe A z x X f)
    (hy : Safe A z x Y g) (hc : Safe A z x Z β) :
    Safe A z x (quot A X Y Z) (f/g) := by
  intro he
  have h := he
  simp only [Plane.quot,Plane.inflate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hm⟩,hl⟩ := h
  have hR := hx.sub hd (Safe.mul hd hy hc) hm
  have hg : Y.ok=true := by
    simp only [Plane.sub,Plane.mul,Bool.and_eq_true] at hm
    exact hm.1.2.1.1
  have hn := (hy hg).ne_zero hd hl
  refine (hc hz).inflate hR hd hl ?_
  apply (mul_le_mul_of_nonneg_right ((hy hg).abs_lower hd) (norm_nonneg _)).trans
  rw [mul_assoc,← norm_mul,mul_sub,mul_div_cancel₀ _ hn]


end PL01.Family.TwoQuery.Slate.Plane
