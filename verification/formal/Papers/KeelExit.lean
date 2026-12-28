import Papers.KeelProject
import Papers.KeelContinue
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

namespace Prefix
variable (K : Prefix R C M₀ W k l n Z G)
include K

lemma advance (a₀ : NextAxis C M₀ V e k l n) (hE : N+1≤finrank ℝ E) (hn : n+1<N)
    (hp : p.val=n+1) {U : Row N} (hu : allowed p U) (hU : ‖U‖≤R.rad)
    (hx : query C.fn M₀ (n+1)-input R Z G n p U∈C.Pᗮ) :
    ∃ D₁ W' Z' H,Prefix R D₁ M₀ W' k l (n+1) Z' H := by
  have ht := amend_same hp R Z U
  have hz := amend_safe K.hz (by omega : p.val<N) hu hU
  obtain ⟨D,H,A⟩ := K.install a₀ hE hn ht hz
  refine ⟨D,_,_,H,K.progress a₀ hn ht hz A ?_⟩
  rw [new_input hp ht A.old,amend_at,A.big.big]
  exact K.residual a₀ U p hx

lemma escape (acc : Access M₀ N k l) (a₀ : NextAxis C M₀ V e k l n)
    (hE : N+1≤finrank ℝ E) (hn : n+1<N)
    (hp : p.val=n+1) {U : Row N} (hu : allowed p U) (hU : R.rad<‖U‖)
    (hx : query C.fn M₀ (n+1)-input R Z G n p U∈C.Pᗮ) :
    Lower R M₀ := by
  obtain ⟨J,hJ,a,ha,rfl⟩ := trim R hu hU
  have ht := amend_same hp R Z J
  have hj : ‖J‖=R.rad := by simpa [Metric.mem_sphere] using hJ.1
  have hz := amend_safe K.hz (by omega : p.val<N) hJ.2 hj.le
  have hr := amend_boundary K.hz (by omega : p.val<N) hJ.2 hj
  obtain ⟨D,H,A⟩ := K.install a₀ hE hn ht hz
  have hs : SilentAfter (R.mat (amend R Z p J)) (n+1) := by
    intro i j hi he
    exact quiet R Z p J (show p.val< i.val by omega) he
  obtain ⟨v,hv,hb⟩ := prepaid hs hz hr A.gram hn.le hE
  have hl := K.pays a₀ hn hp ht hz (amend_at R Z p J) hJ ha hx A
  rw [←A.enter,←A.walls] at hv
  exact Outer.done ⟨A.keeps.history K.log a₀ A.big,K.high.step hn.le A.keeps hl,hv,hb⟩ acc hn
end Prefix

end PL01.Family.Coin.Fixed.Core.Star.Play
