import Papers.AsterSupport
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

variable {X : ℝ → Space} {G : Space}
def contact (P : Law a) (r : ℝ) (i : Fin 3) (X : ℝ → Space) (G : Space) (d : ℝ) :=
  ∀ t∈(P.law i).μ.support,loss X G (r*t) r=d

lemma Share.seen (H : Share X s r G d) (hX : Run X s r) (ht : t∈Icc s r)
    (he : ∀ u∈Icc s t,⟪G,X u⟫=u) : loss (start s X) G t r=d := by
  have h0 := loss_flat ht.1 he
  have h1 : loss X G s r=d := H.val
  have eh : loss (start s X) G t r=loss X G t r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.2]
    intro u hu
    simp only [start_right (ht.1.trans hu.1)]
  rw [eh]
  linarith [loss_add hX.cont G s t r]

lemma Share.contact (H : Share X s r G d) (hX : Run X s r)
    (hm : held P r i s b) (hb : b≤r) (he : ∀ u∈Icc s b,⟪G,X u⟫=u) :
    Pattern.contact P r i (start s X) G d := by
  intro t ht
  have ht' := hm.support t ht
  apply H.seen hX ⟨ht'.1,ht'.2.trans hb⟩
  exact fun _ hu => he _ ⟨hu.1,hu.2.trans ht'.2⟩
lemma Share.at_start (H : Share X s r G d) (hX : Run X s r)
    (hm : held P r i s s) (he : ⟪G,X s⟫=s) :
    Pattern.contact P r i (start s X) G d :=
  H.contact hX hm hX.order (fun u hu => by rw [hu.2.antisymm hu.1,he])

lemma held.terminal (H : held P r i r r) (X : ℝ → Space) (G : Space) :
    contact P r i X G 0 := by
  intro t ht
  have ht' := H.support t ht
  rw [ht'.2.antisymm ht'.1,loss,intervalIntegral.integral_same]
lemma contact.null (hu : P.U i=0) (X : ℝ → Space) (G : Space) (d : ℝ) :
    contact P r i X G d := by
  intro t ht
  have h := (held.empty (r:=r) (s:=1) (b:=0) hu).support t ht
  linarith [h.1,h.2]

lemma contact.actual (H : contact P r i X G d) (hc : Continuous X)
    (a : ℝ) (Y : Space) (t : ℝ) (ht : t∈(P.law i).μ.support) :
    Planar.cost a (r*t)-⟪G,track a r Y X (r*t)⟫=Planar.cost a r-⟪G,Y⟫-d/a := by
  rw [track_loss hc,H t ht]

end PL01.Family.TwoQuery.Pattern
