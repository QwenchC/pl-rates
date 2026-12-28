import Papers.SailPiece
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {Q : E → Grid ι} {P : E → Vec ι} {I : Finset ι}
variable {A : E → Jet ι} {D X T : E → ℝ}
variable {F : Finset ι} {U : Vec ι} {H : E → Vec ι} {w₀ : Word F}

lemma piece_cda (hu : ∀ i,0<U i) (hh : ContDiffAt ℝ ω H x₀)
    (hp : ∀ i∈F, 0<H x₀ i) (w : Word F) (i : ι) :
    ContDiffAt ℝ ω (fun e => piece U w (H e) i) x₀ := by
  by_cases hi : i∈F
  · simp only [piece,ite_eq_left hi]
    have hs : 0<∑ j,U j*minor w (H x₀) i j := by
      apply sum_pos'
      · intro j _
        apply mul_nonneg (hu _).le
        unfold minor
        split_ifs with hj
        · exact (hp _ hj).le
        · exact (hp i hi).le
        exact le_rfl
      exact ⟨i,mem_univ i,mul_pos (hu i) (by simp [minor,hi,hp _ hi])⟩
    have ht : 0< total U := sum_pos' (fun j _ => (hu j).le) ⟨i,mem_univ _,hu i⟩
    have hc (j : ι) : ContDiffAt ℝ ω (fun e => minor w (H e) i j) x₀ := by
      unfold minor
      split_ifs
      · exact contDiffAt_pi.mp hh j
      · exact contDiffAt_pi.mp hh i
      exact contDiffAt_const
    refine ContDiffAt.sqrt ?_ (by positivity)
    fun_prop
  simp only [piece,ite_eq_right hi]
  exact contDiffAt_const

lemma branch_local [Nonempty ι] (hq : ContDiffAt ℝ ω Q x₀)
    (hd : ContDiffAt ℝ ω D x₀) (hz : D x₀=0)
    (hu : ∀ i,0<U i) (he : Q x₀=diag U) (hf : F≠Finset.univ)
    (hh : ContDiffAt ℝ ω H x₀) (hp : ∀ i∈F,0<H x₀ i) (w : Word F) :
    Varies (fun e => branch U w (Q e) (D e) (H e)) x₀ ∧
    ∀ᶠ e in 𝓝 x₀, Decr (H e) w.val → Route (Q e) (D e) (Finset.univ \ F)
      (branch U w (Q e) (D e) (H e)) := by
  have hr : regular (Q x₀) Finset.univ := by rw [he];exact regular_diag hu _
  have hm : 0< mass (Q x₀) := by rw [he];exact diag_mass hu
  have hb := launch_cda hq hr hm
  have hv : (launch (Q x₀)).v=(launch (diag U)).v := by rw [he]
  obtain ⟨h,g⟩ := run_local hq hd hz (Y:=fun e => piece U w (H e))
    (piece_cda hu hh hp w) hu he hb (by rw [he];rfl) hv (w.ok hf)
  have hp' : ∀ᶠ e in 𝓝 x₀,∀ i∈F,0<H e i := by
    rw [eventually_all]
    intro i
    by_cases hi : i∈F
    · filter_upwards [(contDiffAt_pi.mp hh i).continuousAt.eventually (lt_mem_nhds (hp i hi))]
        with _ p _
      exact p
    exact Eventually.of_forall fun _ h => (hi h).elim
  refine ⟨h,?_⟩
  filter_upwards [g,hp',hr.event hq,(mass_cda hq hr).continuousAt.eventually
    (lt_mem_nhds hm)] with e he hp hr hm d
  rw [w.property.2] at he
  refine he (.start hr hm) ?_ ?_
  · rw [piece_eq _ d hp]
    exact (pin_order d).duration hu
  intro i _
  exact by unfold piece;split <;> positivity

lemma finish_route [Nonempty ι] (hq : ContDiffAt ℝ ω Q x₀)
    (hd : ContDiffAt ℝ ω D x₀) (hz : D x₀=0)
    (hu : ∀ i,0<U i) (he : Q x₀=diag U) (hf : F≠Finset.univ)
    (hh : ContDiffAt ℝ ω H x₀) (hp : ∀ i∈F,0<H x₀ i) :
    ∀ᶠ e in 𝓝 x₀,Route (Q e) (D e) (Finset.univ \ F)
      (finish U F (Q e) (D e) (H e)) := by
  have h := eventually_all.mpr (fun w : Word F => (branch_local hq hd hz hu he hf hh hp w).2)
  filter_upwards [h] with e g
  exact g (sorted F (H e)) (sorted_order F _)

end PL01.Family.Coin.Fixed.Core.Saddle
