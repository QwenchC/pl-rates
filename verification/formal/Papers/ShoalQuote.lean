import Papers.ShoalSelection
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {F : Finset (Ix N)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Panel (N : ℕ) := Mat N × Row N
def frozen (δ : ℝ) (A : Jet (Ix N)) : Panel N :=
  (fun i j => A.t/Saddle.total A.first*(A.second i j/2),
   fun i => A.t/Saddle.total A.first*δ*theta A i)
def bill0 (M : Mat N) : Panel N :=
  (fun i j => Saddle.coef M Finset.univ i*Saddle.coef M Finset.univ j/(2*Saddle.mass M^2),0)
def quote (R : Solver U F H) (x : Inp N) := frozen x.1.2 (R.row x)

lemma quote_flat (h : Cold M A) (hp : 0<Saddle.mass M) (ht : A.t=Saddle.speed M)
    (hz : 0<A.len) : frozen 0 A=bill0 M := by
  refine Prod.ext ?_ ?_
  · funext i j
    simp only [frozen,bill0,h.sum,h.2.2.2,ht]
    field_simp
    linear_combination Saddle.coef M Finset.univ i*Saddle.coef M Finset.univ j*speed_square hp
  funext i
  simp [frozen,bill0]

lemma weight_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {Y : E → Jet (Ix N)} {r : E → ℝ}
    (hr : ContDiffAt ℝ ω r x₀) (ha : Varies Y x₀) (hp : 0<Saddle.total (Y x₀).first) :
    ContDiffAt ℝ ω (fun x => frozen (r x) (Y x)) x₀ := by
  have hl := ha.t.div (first_cda ha) hp.ne'
  exact ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    hl.mul ((ha.second i j).div_const _)) (contDiffAt_pi.mpr fun i =>
      (hl.mul hr).mul (contDiffAt_pi.mp (theta_cda ha) i))

lemma patch_cold (C : Center U F H) (hf : F.Nonempty) (w : Word F) :
    let A := patch U w (refPt U H)
    Cold (Saddle.diag U) A ∧ A.t=Saddle.speed (Saddle.diag U) ∧ 0<A.len := by
  have hs := one_div_pos.mpr (sqrt_pos.mpr (diag_mass C.wt))
  have hr := run_flat (Saddle.diag U) Finset.univ (launch (Saddle.diag U)) (piece U w H) w.val
  refine ⟨(Cold.init _).run hs _ _ _,hr.1,?_⟩
  change 0<(Saddle.run (Saddle.diag U) 0 Finset.univ (launch (Saddle.diag U)) (piece U w H) w.val).len
  rw [hr.2.2.2]
  exact add_pos_of_nonneg_of_pos le_rfl (peak_piece_pos C.wt hf C.bright w)

lemma quote_strict (R : Solver U F H) (hf : F.Nonempty) :
    Strict (quote R) (refPt U H) := by
  have ha : ∀ᶠ Y in 𝓝 H,frozen 0 (matched U F (refPt U Y))=bill0 (Saddle.diag U) := by
    filter_upwards [bright_near R.center.bright] with Y h
    have C : Center U F Y := ⟨R.center.wt,R.center.proper,h⟩
    obtain ⟨h₁,h₂,h₃⟩ := patch_cold C hf (sorted F Y)
    exact quote_flat h₁ (diag_mass C.wt) h₂ h₃
  have h : Strict (fun x => frozen (R.ask x).1.2 (R.row x)) (refPt U H) := by
    apply through R (fun x A => frozen x.1.2 A) _ ha
    intro w
    obtain ⟨h₁,_,h₃⟩ := patch_cold R.center hf w
    exact weight_smooth (r:=fun x : Inp N => x.1.2) (by fun_prop)
      (R.center.patch_cda w) (by rw [h₁.sum];exact mul_pos h₃ (diag_mass R.center.wt))
  obtain ⟨D,hD⟩ := h
  refine ⟨D,hD.congr_of_eventuallyEq ?_⟩
  filter_upwards [(R.center.germ R.proof).2.2] with x hx
  have he := congrArg Prod.fst hx.1
  change (R.ask x).1=x.1 at he
  simp only [quote,he]

end PL01.Family.Coin.Fixed.Core.Star
