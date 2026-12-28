import Papers.GroveTransfer
import Papers.CedarTail
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

def fromJet (A B : Grid) (X : Jet) : Box :=
  let G := B.atInt X
  ⟨copy A G,X.err+B.linSize X+space A.d G (2*B.d),X.ok⟩

structure Adapt (A B : Grid) : Prop extends Room A where
  scale : A.unit=B.unit
  range : A.d≤2*B.d

lemma reuse {B : Grid} {U : ℕ → ℂ} {X : Jet} (S : Adapt A B) (hz : ‖z‖≤1)
    (hU : Domain B (z/2) U) (H : Correct B (z/2) U X f) (x : ℂ) :
    Safe A z x (fromJet A B X) f := by
  intro h
  obtain ⟨F,G,hF,he⟩ := H h
  have hh : Signed 512 192 (2*B.d) X.p (B.atInt X) := by
    have hp := hF.val.toSigned
    rw [Grid.cols,one_mul] at hp
    exact hp.congr (fun i hi => (hp.get hi).symm)
  have h₀ : ‖(A.unit:ℂ)*f-horner (2*B.d) (B.atInt X) (z/2)‖≤(X.err:ℝ)+B.linSize X := by
    have hv := hF.val.toSigned
    rw [Grid.cols,one_mul] at hv
    rw [S.scale,horner_congr (F:=B.atInt X) (G:=F) (fun i hi => hv.get hi)]
    rw [show (B.unit:ℂ)*f-horner (2*B.d) F (z/2)=
      (B.unit*f-model B F G (z/2) U)+rows B.d B.n G (z/2) U by rw [model];ring]
    exact (norm_add_le ..).trans (add_le_add he (hF.vg hU))
  refine ⟨_,copy_valid S.toRoom hh S.range,?_⟩
  have hi := dist_triangle ((A.unit:ℂ)*f) (horner (2*B.d) (B.atInt X) (z/2))
    (value A (reduced A.d (B.atInt X)) z x)
  simp only [dist_eq_norm_sub] at hi
  rw [fromJet]
  simp only [Nat.cast_add]
  exact hi.trans (add_le_add h₀ (reduce_error S.toRoom S.range _ hz _))

end PL01.Family.TwoQuery.Slate.Plane
