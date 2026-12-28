import Papers.TwinLeading
import Papers.TwinCancel
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

def turn (k : ℕ) (X : Panel N) :=
  dotV (revise X.1) (origin N k)+dotV (share N) X.2

lemma dotV_d {Q P : ℝ → Row N} (hp : HasDerivAt Q U 0) (hq : HasDerivAt P V 0) :
    HasDerivAt (fun t => dotV (Q t) (P t)) (dotV U (P 0)+dotV (Q 0) V) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (hasDerivAt_pi.mp hp i).mul (hasDerivAt_pi.mp hq i)
  simp only [sum_add_distrib] at h
  exact h

lemma linear_d {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

lemma level_d (hn : 2≤N) (hk : k<N) (X : Panel N) :
    HasDerivAt (fun t : ℝ => firstHeight (typical N k+t • X))
      (2*turn k X/widthB N k+4*widthB N k*drift X.1) 0 := by
  have h₀ : 0<N := by omega
  let M := fun t : ℝ => seed N+t • X.1
  have e : M 0=seed N := by simp [M]
  have d : HasDerivAt M X.1 0 := linear_d _ _
  let H := fun t : ℝ => origin N k+t • X.2
  have h : HasDerivAt H X.2 0 := linear_d _ _
  have e' : H 0=origin N k := by simp [H]
  have g := dotV_d (weights_d h₀ e d) h
  have hu : dotV (weightsAt (M 0)) (H 0)=Core.width N k := by
    rw [e,e',weights_seed h₀,dot_origin h₀ hk]
  have hW := width_pos (k:=k) hn
  have hp : 2*dotV (weightsAt (M 0)) (H 0)≠0 := by rw [hu];positivity
  have hB := bpos hn k
  have hm : Saddle.mass (M 0)≠0 := by rw [e,mass_seed h₀];norm_num
  convert! ((g.const_mul 2).sqrt hp).div (mass_d h₀ e d) hm using 1
  simp only [e,e',weights_seed h₀,mass_seed h₀,dot_origin h₀ hk,turn]
  rw [←widthB]
  field_simp
  ring

lemma correction_d (hn : 2≤N) (hk : k<N) (R : Device N k) (h : Clean k X)
    {D : Laboratory N →L[ℝ] ℝ} (hd : HasStrictFDerivAt (correction R) D (atZero N k)) :
    D (0,X) = 2*turn k X/widthB N k+4*widthB N k*drift X.1 := by
  have hc : Tendsto (fun t : ℝ => typical N k+t • X) (𝓝 0) (𝓝 (typical N k)) := by
    simpa using (linear_d (typical N k) X).continuousAt.tendsto
  refine (deriv_ray hd.hasFDerivAt (0,X)).unique ((level_d hn hk X).congr_of_eventuallyEq ?_)
  filter_upwards [hc.eventually (cold_square hn R)] with t ht
  simpa [atZero] using (ht ((clean_seed _ _).plus h t)).2

end PL01.Family.Coin.Fixed.Core.Star
