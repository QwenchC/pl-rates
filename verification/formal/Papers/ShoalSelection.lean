import Papers.ShoalGluing
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {F : Finset (Ix N)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Inp (N : ℕ) := Saddle.Input (Ix N)

def Strict {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) (x : E) : Prop :=
  ∃ D : E →L[ℝ] G,HasStrictFDerivAt f D x

lemma Strict.comp {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → G} {g : G → Z} {x : E} (hg : Strict g (f x)) (hf : Strict f x) :
    Strict (g ∘ f) x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨_,hb.comp x ha⟩

lemma Strict.cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {x : E} (hf : Strict f x) : ContinuousAt f x :=
  hf.choose_spec.continuousAt

lemma Strict.of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → G} {x : E} (h : ContDiffAt ℝ ω f x) : Strict f x :=
  ⟨_,h.hasStrictFDerivAt (by simp)⟩

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
lemma matching (C : Center U F H) (φ : Inp N → Jet (Ix N) → G) :
    Selection sector (fun x => φ x (matched U F x))
      (fun w : Word F => fun x => φ x (patch U w x)) (refPt U H) := by
  refine ⟨C.selected.covers,C.selected.closed,?_⟩
  have ht : ContinuousAt (fun x : Inp N => x.2) (refPt U H) := continuousAt_snd
  filter_upwards [ht.eventually (bright_near C.bright)] with x hx w hw
  rw [matched,patch,branch_eq C.wt (show Decr x.2 w.val from hw) hx]

lemma ask_strict (R : Solver U F H) : Strict R.ask (refPt U H) := by
  have h := R.proof.smooth
  rwa [R.center.fixed H R.center.bright] at h

lemma through (R : Solver U F H) (φ : Inp N → Jet (Ix N) → G) (z : G)
    (hv : ∀ᶠ Y in 𝓝 H, φ (refPt U Y) (matched U F (refPt U Y))=z)
    (hd : ∀ w : Word F,ContDiffAt ℝ ω (fun x => φ x (patch U w x)) (refPt U H)) :
    Strict (fun x => φ (R.ask x) (R.row x)) (refPt U H) := by
  have hg : Strict (fun x => φ x (matched U F x)) (R.ask (refPt U H)) := by
    rw [R.start]
    exact strict_glue (matching R.center φ) z hv (fun w _ => hd w)
  exact hg.comp (ask_strict R)

end PL01.Family.Coin.Fixed.Core.Star
