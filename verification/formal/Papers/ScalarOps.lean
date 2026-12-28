import Papers.NameValues
/-! The usual total field operations and the nonnegative square root. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

namespace Scalar

lemma zero : Scalar L R (fun _ => 0) := raw R.zero_mem
lemma one : Scalar L R (fun _ => 1) := raw R.one_mem

lemma add (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => f z+g z) :=
  h.binary k (T:=(·+·)) fun {_ S _ _} a b => raw (S.add_mem a b)
lemma neg (h : Scalar L R f) : Scalar L R (fun z => -f z) :=
  h.unary (T:=Neg.neg) fun {_ S _} a => raw (S.neg_mem a)
lemma sub (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => f z-g z) :=
  h.binary k (T:=(·-·)) fun {_ S _ _} a b => raw (S.sub_mem a b)
lemma mul (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => f z*g z) :=
  h.binary k (T:=(·*·)) fun {_ S _ _} a b => raw (S.mul_mem a b)
lemma pow (h : Scalar L R f) (n : ℕ) : Scalar L R (fun z => f z^n) :=
  h.unary (T:=(·^n)) fun {_ S _} a => raw (S.pow_mem a n)

lemma inv (h : Scalar L R f) : Scalar L R (fun z => (f z)⁻¹) := by
  apply of_graph
  have ht := snd L R
  refine (((h.fst.eq zero).both (ht.eq zero)).either
    ((h.fst.mul ht).eq one)).iff fun z => ?_
  by_cases he : f z.1=0
  · simp [he,eq_comm]
  simp only [he,false_and,false_or]
  constructor
  · intro hh
    calc (f z.1)⁻¹ = (f z.1)⁻¹ * (f z.1*z.2) := by rw [hh,mul_one]
      _ = z.2 := by rw [← mul_assoc,inv_mul_cancel₀ he,one_mul]
  intro hh
  rw [← hh,mul_inv_cancel₀ he]

lemma div (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => f z/g z) := by
  simp only [div_eq_mul_inv]
  exact h.mul k.inv
lemma two : Scalar L R (fun _ => 2) := by simpa only [one_add_one_eq_two] using (one (L:=L) (R:=R)).add one
lemma branch (p : Good L R P) (h : Scalar L R f) (k : Scalar L R g) :
    Scalar L R (fun z => if P z then f z else g z) := by
  apply of_graph
  exact ((p.fst.both h.graph).either (p.fst.neg.both k.graph)).iff fun z =>
    by by_cases he : P z.1 <;> simp [he]
lemma min (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => Min.min (f z) (g z)) :=
  by simpa only [min_def] using branch (h.le k) h k
lemma max (h : Scalar L R f) (k : Scalar L R g) : Scalar L R (fun z => Max.max (f z) (g z)) :=
  by simpa only [max_def] using branch (h.le k) k h
lemma abs (h : Scalar L R f) : Scalar L R (fun z => |f z|) := by
  simp only [abs_eq_max_neg]
  exact h.max h.neg

lemma sqrt (h : Scalar L R f) : Scalar L R (fun z => √(f z)) := by
  apply of_graph
  let g := h.max zero
  have ht := snd L R
  refine (((zero.le ht).both ((ht.pow 2).eq g.fst))).iff fun z => ?_
  rw [← Real.sq_sqrt']
  constructor
  · rintro ⟨h1,h2⟩
    exact (sq_eq_sq₀ h1 (sqrt_nonneg _)).mp h2 |>.symm
  intro he
  rw [← he]
  exact ⟨sqrt_nonneg _,rfl⟩
end Scalar

end PL01.Family.RealSigns
