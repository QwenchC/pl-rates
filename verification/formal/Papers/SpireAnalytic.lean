import Papers.SpireSmooth
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {P : E → Slot N} {R : E → Row N} {O M D : E → Mat N}
  {A : E → Jet (Ix N)} {X Y : E → ℝ} {p q : Ix N}

lemma local_near (hp : ContDiffAt ℝ ω P x₀) (hr : Local (P x₀)) :
    ∀ᶠ x in 𝓝 x₀, Local (P x) := by
  have h : ∀ᶠ x in 𝓝 x₀, ∀ i,0<(P x).1 i := eventually_all.mpr fun i =>
    (contDiffAt_pi.mp hp.fst i).continuousAt.eventually (lt_mem_nhds (hr.pos i))
  filter_upwards [h,hr.reg.event (x₀:=x₀) (Q:=fun e => matrix (P e)) (matrix_cda hp hr.pos)] with _ hu hv
  exact ⟨hu,hv⟩

lemma update_cda (k : ℕ) (hn : 0<N) (hd : ContDiffAt ℝ ω X x₀) (hp : ContDiffAt ℝ ω P x₀)
    (ha : Varies A x₀) (H : Stage (P x₀) (A x₀)) (hz : X x₀=0) :
    ContDiffAt ℝ ω (fun e => update k (X e) (P e) (A e)) x₀ := by
  have hl := load_cda k hd hp ha H hz
  have ht := startT_cda k hd hp ha H hz
  have hf : ContDiffAt ℝ ω (fun e => factor k (X e) (P e) (A e)) x₀ :=
    (ht.pow 2).mul (total_cda (P:=fun e => load k (X e) (P e) (A e)) (contDiffAt_pi.mpr hl))
  have he : factor k (X x₀) (P x₀) (A x₀)≠0 := by
    rw [hz,H.factor0 hn]
    exact (mul_pos (by norm_num) (wt_pos hn)).ne'
  unfold update
  dsimp only
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (hf.pow 2)))
  · exact contDiffAt_pi.mpr fun i => (hl i).div hf he
  · refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    split
    · exact (mult_cda hp).mul (taxD_cda k hd hp ha H i j)
    exact contDiffAt_const
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  split
  · exact ((contDiffAt_const.mul (hl i)).mul (hl j)).add (gain_cda k hd hp ha H i j)
  exact contDiffAt_const

lemma arc_cda {Y : E → Row N} (k : ℕ) (hn : 0<N) (hk : k<N)
    (hd : ContDiffAt ℝ ω X x₀) (hz : X x₀=0) (hp : ContDiffAt ℝ ω P x₀)
    (he : P x₀=initial N) (hy : ContDiffAt ℝ ω Y x₀) (he' : Y x₀=origin N k)
    (w : Word (free N k)) :
    Varies (fun e => Saddle.branch (share N) w (matrix (P e)) (X e) (Y e)) x₀ := by
  have hr : Local (P x₀) := he.symm ▸ init_local hn
  exact (branch_local (matrix_cda hp hr.pos) hd hz (share_pos hn)
    (by rw [he,matrix_initial];rfl) (subset hk) hy (by rw [he'];exact (proper hk).bright) w).1

end PL01.Family.Coin.Fixed.Core.Star
