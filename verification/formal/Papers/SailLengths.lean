import Papers.SailParam
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}
variable {F : Finset ι}
variable [Nonempty ι]

namespace Center
variable (R : Center U F H)
include R

theorem inverse :
    ∃ G B,Solved sector (supply U F) (lane (F:=F) U) (refPt U H) G B := by
  have h := R.selected
  unfold refPt at h ⊢
  apply sector_inverse h
  · exact (bright_near R.bright).mono fun _ hp => R.fixed _ hp
  · exact fun j _ => R.lane_cda _
  intro j _ x y e
  have hf := ((R.lane_cda j).hasStrictFDerivAt (by simp)).hasFDerivAt
  unfold refPt at hf
  have eq (v : Grid ι × ℝ) := along_first hf (Eventually.of_forall (fun _ => rfl)) v
  exact (eq x).symm.trans (e.trans (eq y))

lemma near_route : ∀ᶠ x in 𝓝 (refPt U H),
    Route x.1.1 x.1.2 (Finset.univ \ F) (matched U F x) :=
  finish_route (Q:=fun x : Input ι => x.1.1) (D:=fun x => x.1.2) (H:=fun x => x.2)
    (by fun_prop) (by fun_prop) rfl R.wt rfl R.proper (by fun_prop) R.bright

lemma germ {G : Input ι → Input ι} {B : Word F → Input ι → Input ι}
    (K : Solved sector (supply U F) (lane U) (refPt U H) G B) :
    G (refPt U H)=refPt U H ∧
    Tendsto G (𝓝 (refPt U H)) (𝓝 (refPt U H)) ∧
    ∀ᶠ x in 𝓝 (refPt U H), supply U F (G x)=x ∧
      Route x.1.1 x.1.2 (Finset.univ \ F) (matched U F (G x)) ∧
      (∀ j∈F, (matched U F (G x)).gap j=x.2 j) := by
  have h := R.fixed H R.bright
  have ho := K.origin
  rw [h] at ho
  obtain ⟨D,hD⟩ := K.smooth
  have hr := K.right
  rw [h] at hD hr
  have ht := hD.continuousAt.tendsto
  rw [ho] at ht
  refine ⟨ho,ht,?_⟩
  filter_upwards [hr,ht.eventually R.near_route] with x he hc
  have hx := congrArg Prod.fst he
  change (G x).1=x.1 at hx
  rw [hx] at hc
  refine ⟨he,hc,?_⟩
  intro j hj
  have hy := congrArg Prod.snd he
  change bind F (matched U F (G x)).gap (G x).2=x.2 at hy
  rw [←hy,bind,ite_eq_left hj]
end Center

end PL01.Family.Coin.Fixed.Core.Saddle
