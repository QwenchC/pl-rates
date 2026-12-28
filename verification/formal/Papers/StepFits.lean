import Papers.StepMotion
import Papers.StepCover
import Papers.TrailRead
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

open Trails
omit [FiniteDimensional ℝ E]

lemma perps (hx : x∈P) : Perp (↑(Pᗮ) : Set E) x :=
  fun _ hz => (P.mem_orthogonal' _).mp hz _ hx

lemma Data.fits (H₀ : Data R P G T Z A τ n) (d : Scale R δ A)
    (he : e∈Pᗮ) (hd : ‖e‖=1) (hn : n+1=N) (hi : i≤ n) :
    Trails.fits (δ^2) 0 (↑((extended P e)ᗮ) : Set E) (cover A G T n e) (T i) (-bill A i) := by
  obtain ⟨H₁,hm⟩ := H₀.finish d he hd hn
  have hi' := hi.trans_lt H₀.age
  apply (H₁.motion d hi' H₀.nn H₀.radius hm).fits (by simp)
    (perps (mem_sup_left (H₀.tip i hi))) (perps H₁.z) (perps (H₁.inside i))
  intro w hw
  obtain ⟨j,hj,h,hp,hc⟩ := H₀.wall_cover he hn d.Ap hi hw
  refine ⟨?_,sub_nonneg.mp hp,?_⟩
  · rw [h,H₁.pair _ hj]
  apply le_trans _ hc
  rw [h]
  exact H₁.ceiling hi' hj H₀.nn

end PL01.Family.Coin.Fixed.Core.Steps
