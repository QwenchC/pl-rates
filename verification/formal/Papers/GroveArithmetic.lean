import Papers.GroveBox
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}

lemma Safe.add (S : Context A z x) (hx : Safe A z x X f) (hy : Safe A z x Y g) :
    Safe A z x (Plane.add A X Y) (f+g) := by
  intro h
  simp only [Plane.add,Bool.and_eq_true] at h
  obtain ⟨F,H,hf⟩ := hx h.1.1
  obtain ⟨G,K,hg⟩ := hy h.1.2
  refine ⟨_,H.add K S.toRoom h.2,?_⟩
  rw [value_add,show (A.unit:ℂ)*(f+g)-(value A F z x+value A G z x)=
    (A.unit*f-value A F z x)+(A.unit*g-value A G z x) by ring]
  change _≤((X.err+Y.err:ℕ):ℝ)
  rw [Nat.cast_add]
  exact (norm_add_le ..).trans (add_le_add hf hg)

lemma Safe.sub (S : Context A z x) (hx : Safe A z x X f) (hy : Safe A z x Y g) :
    Safe A z x (Plane.sub A X Y) (f-g) := by
  intro h
  simp only [Plane.sub,Bool.and_eq_true] at h
  obtain ⟨F,H,hf⟩ := hx h.1.1
  obtain ⟨G,K,hg⟩ := hy h.1.2
  refine ⟨_,H.sub K S.toRoom h.2,?_⟩
  rw [value_sub,show (A.unit:ℂ)*(f-g)-(value A F z x-value A G z x)=
    (A.unit*f-value A F z x)-(A.unit*g-value A G z x) by ring]
  change _≤((X.err+Y.err:ℕ):ℝ)
  rw [Nat.cast_add]
  exact (norm_sub_le ..).trans (add_le_add hf hg)

lemma Safe.mul (S : Context A z x) (hx : Safe A z x X f) (hy : Safe A z x Y g) :
    Safe A z x (Plane.mul A X Y) (f*g) := by
  intro h
  simp only [Plane.mul,Bool.and_eq_true] at h
  have hp : ‖(A.unit:ℂ)*f‖≤ total A X := by
    rw [norm_mul,Complex.norm_natCast]; exact (hx h.1.1).bound S
  obtain ⟨F,H,hf⟩ := hx h.1.1
  obtain ⟨G,K,hg⟩ := hy h.1.2
  have hq : ‖value A G z x‖≤ metric A Y := K.norm S
  let q := conv (lim A) F G
  let r := rounded A.bits (mask A) q
  let p := pair A X.word Y.word
  obtain ⟨hr,hm⟩ := H.pair K S.toRoom h.2
  have hb : ‖(A.unit:ℂ)^2*(f*g)-value A q z x‖≤cross A X Y := by
    have he : (A.unit:ℂ)^2*(f*g)-value A q z x=
        A.unit*f*(A.unit*g-value A G z x)+value A G z x*(A.unit*f-value A F z x) := by
      dsimp only [q];rw [value_mul H.pad K.pad];ring
    rw [he,cross,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul (value A G z x)]
    exact add_le_add (mul_le_mul hp hg (norm_nonneg _) (by positivity))
      (mul_le_mul hq hf (norm_nonneg _) (by positivity))
  have hl : ‖value A q z x-A.unit*value A r z x‖≤(p.err:ℝ)*A.unit := by
    rw [← value_scale,← value_sub]
    apply (value_norm S.p S.q _ _).trans
    exact_mod_cast hm
  refine ⟨r,hr,?_⟩
  have he := scale_error (A:=A) (b:=(Plane.mul A X Y).err) hb hl rfl
  rw [show (A.unit:ℂ)^2*(f*g)-value A q z x+(value A q z x-A.unit*value A r z x)=
    (A.unit*(f*g)-value A r z x)*A.unit by ring,norm_mul,Complex.norm_natCast] at he
  exact le_of_mul_le_mul_right he A.up_real

end PL01.Family.TwoQuery.Slate.Plane
