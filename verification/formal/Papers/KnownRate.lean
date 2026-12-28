import Papers.RateSector
/-! Definability over the original parameter ring, with no arbitrary real constants. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

open Sector
structure Known (L : Logic) (R : Subring (α → ℝ)) (κ : Param) : Prop where
  a : Scalar L R (fun _ => κ.a)
  m : Scalar L R (fun _ => κ.m)
  ok : Accept κ.K

lemma gap_scalar (h : Scalar L R f) (k : Scalar L R g) :
    Scalar L R (fun z => sin (arctan (g z)-arctan (f z))) := by
  simp only [sin_sub,sin_arctan,cos_arctan]
  have hf := (Scalar.one.add (h.pow 2)).sqrt
  have hg := (Scalar.one.add (k.pow 2)).sqrt
  exact ((k.div hg).mul (Scalar.one.div hf)).sub ((Scalar.one.div hg).mul (h.div hf))

namespace Known
variable (H : Known L R κ)
include H
lemma fst : Known L (grow R) κ := ⟨H.a.fst,H.m.fst,H.ok⟩
lemma ratio_K : RationalScale κ.K := ⟨κ.Kpos,H.ok.1⟩
lemma curved : κ.m≠0 := fun h => H.ok.2 (Param.zero_m h).2
lemma n_def : Scalar L R (fun _ => κ.n) := Scalar.one.sub H.m
lemma b_def : Scalar L R (fun _ => κ.b) := (H.a.add H.m).div H.a
lemma K : Scalar L R (fun _ => κ.K) := H.b_def.sqrt

lemma bd : Scalar L R (fun _ => boundary κ) := by
  have hB := H.a.add H.n_def
  have hA := H.a.add H.m
  have h4 : Scalar L R (fun _ => 4) := by
    simpa only [show (2:ℝ)+2=4 by norm_num] using (Scalar.two (L:=L) (R:=R)).add Scalar.two
  exact (((hB.pow 2).add (h4.mul hA)).sqrt.sub hB).div (Scalar.two.mul hA)

lemma target_graph (h : Scalar L R f) (k : Scalar L R g) :
    Scalar L R (fun x => target κ (f x) (g x)) := (k.add (H.m.mul h)).div H.n_def

lemma balance_graph (h : Scalar L R f) (k : Scalar L R g) :
    Good L R (fun x => balance κ (f x) (g x)) := by
  have ht := H.target_graph h k
  exact (h.lt k).both ((h.le ht).both (fold_good H.ratio_K
    (gap_scalar (h.div H.K) (k.div H.K)) (gap_scalar h ht)))

lemma root_graph (h : Scalar L R f) : Scalar L R (fun x => root κ (f x)) := by
  let A (x : α) (v : ℝ) := (0≤f x ∧ balance κ (f x) v) ∨ (f x<0 ∧ v=0)
  apply Scalar.implicit (A:=A)
  · have ht := Scalar.snd L R
    exact ((Scalar.zero.le h.fst).both (H.fst.balance_graph h.fst ht)).either
      ((h.fst.lt .zero).both (ht.eq .zero))
  · intro x
    rcases le_or_gt 0 (f x) with e|e
    · exact .inl ⟨e,balance_root κ e⟩
    exact .inr ⟨e,by simp [root,e.not_ge]⟩
  rintro x v (⟨e,hv⟩|⟨e,rfl⟩)
  · exact balance_only H.curved e hv
  simp [root,e.not_ge]
end Known

end Rates

end PL01.Family.RealSigns
