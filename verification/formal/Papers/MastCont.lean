import Papers.MastLocal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X₀ Y₀ : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {X Y : Panel N} {R₀ : Device N k}

lemma local_price (hn : 2≤N) (R : Device N k) :
    ∀ᶠ x in 𝓝 (atZero N k), ContinuousAt (quoteAt R) x := by
  have hr := inverse_cont R.center.selected R.proof
  rw [R.center.fixed _ R.center.bright] at hr
  let φ := fun (x : Inp N) (A : Jet (Ix N)) => frozen x.1.2 A
  have hq := matching R.center φ
  have hg : ∀ w : Word (free N k), Decr (origin N k) w.val →
      ContDiffAt ℝ ω (fun x => φ x (patch (share N) w x)) (refPt (share N) (origin N k)) := by
    intro w _
    obtain ⟨h,_,ht⟩ := patch_cold R.center (exists_free hn k) w
    exact weight_smooth (r:=fun x : Inp N => x.1.2) (by fun_prop)
      (R.center.patch_cda w) (by rw [h.sum];exact mul_pos ht (diag_mass R.center.wt))
  have hm := selection_cont hq hg
  have ha := R.tends.eventually hm
  have hc := (R.center.germ R.proof).2.2
  have hv : ∀ᶠ x in 𝓝 (refPt (share N) (origin N k)),ContinuousAt (quote R) x := by
    filter_upwards [hr,ha,eventually_eventually_nhds.mpr hc] with x hi hx he
    refine (hx.comp hi).congr ?_
    filter_upwards [he] with u hu
    have ht := congrArg Prod.fst hu.1
    change (R.ask u).1=u.1 at ht
    simp only [Function.comp_apply,φ,quote,ht,Solver.row]
  have ht := (arrange_cda (atZero N k)).continuousAt
  filter_upwards [ht.eventually hv] with x hx
  exact (linearCash N).continuous.continuousAt.comp (hx.comp (arrange_cda x).continuousAt)

def GoodAt (R : Device N k) (δ : ℝ) (X : Panel N) :=
  ContinuousAt (quoteAt R) (δ,X) ∧ Usable R δ X ∧
  ∀ᶠ Y in 𝓝 X, Clean k Y → Usable R δ Y

lemma Couple.active (K : Couple N k) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),GoodAt K.test δ (issue k (K.block δ)) := by
  have ht := (issue_limit K).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have he := small K.hn K.test
  filter_upwards [ht.eventually (local_price K.hn K.test),ht.eventually he,
    ht.eventually (eventually_eventually_nhds.mpr he),self_mem_nhdsWithin] with δ hc hu hx hp
  refine ⟨hc,hu hp ⟨matrix_symm _ _,gap_pin _ _ _⟩,?_⟩
  have h : ContinuousAt (fun x => (δ,x)) (issue k (K.block δ)) := by fun_prop
  exact (h.eventually hx).mono fun x hx => hx hp

end PL01.Family.Coin.Fixed.Core.Star
