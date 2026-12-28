import Papers.SlateFields
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

def Grid.localAngle (A : Grid) (X : Jet) (n : ℕ) :=
  A.mul X (A.phi (A.mul X X) 0 n)
def localAngle (z : ℂ) := z*phi 0 (z*z)

lemma Link.localAngle (H : Link L₀ X M f₀) (n : ℕ) :
    Link L₀ (A.localAngle X n) (fun t => Slate.localAngle (M t)) (Real.arctan f₀) := by
  intro he
  have hh := (H.mul ((H.mul H).phi 0 n)) he
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hx
  have hi : (A.phi (A.mul X X) 0 n).ok=true := by
    simp only [Grid.localAngle,Grid.mul,Bool.and_eq_true] at he
    exact he.1.1.2
  simp only [Grid.phi,Jet.enlarge,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hs := ((H.mul H).correct hi.2.1).small L₀.dom hi.2.2
  have hj : ‖M L₀.t‖<1 := by
    rw [norm_mul] at hs
    nlinarith
  have ht : X.ok=true := by
    simp only [Grid.localAngle,Grid.mul,Bool.and_eq_true] at he
    exact he.1.1.1
  change M L₀.t*Slate.phi 0 (M L₀.t*M L₀.t)=_
  rw [← sq,← arc hj,(H ht).2.2 hx,Complex.ofReal_arctan]

lemma Link.positive (H : Link L₀ X M f₀) (hx : X.ok=true) (hp : 0<A.positive X) (h : L₀.real) :
    0<f₀ := by
  have hr := (H hx).1.pos_re L₀.sm L₀.dom hp
  rwa [(H hx).2.2 h,ofReal_re] at hr
lemma Link.negative (H : Link L₀ X M f₀) (hx : X.ok=true) (hp : 0<A.negative X) (h : L₀.real) :
    f₀<0 := by
  have hr := (H hx).1.neg_re L₀.sm L₀.dom hp
  rwa [(H hx).2.2 h,ofReal_re] at hr

lemma Link.check {test : Bool} (H : Link L₀ X M f₀)
    (e : test=true → X.ok=true → L₀.real → f₀=g₀) :
    Link L₀ {X with ok:=X.ok && test} M g₀ := by
  intro h
  have hh : X.ok=true ∧ test=true := Bool.and_eq_true_iff.mp h
  obtain ⟨he,hm,hr⟩ := H hh.1
  exact ⟨he.flag _,hm,fun hx => by rw [hr hx,e hh.2 hh.1 hx]⟩

end PL01.Family.TwoQuery.Slate
