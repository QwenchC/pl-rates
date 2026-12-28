import Papers.SpireInvert
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma read_system (h : system k e=source N k δ) :
    e.1.1=δ ∧ e.1.2=stepSlot k e ∧
    (∀ j∈free N k,(arc k e e.1.2).gap j=gap k (table e.1.2) (matrix e.1.2) j) := by
  have h₁ : e.1.1=δ := congrArg (fun x : State N => x.1.1) h
  have h₂ : e.1.2-stepSlot k e+initial N=initial N := congrArg (fun x : State N => x.1.2) h
  have h₃ := congrArg Prod.snd h
  have he := sub_eq_zero.mp (add_eq_right.mp h₂)
  refine ⟨h₁,he,?_⟩
  simp only [system,source,←he,add_eq_right,sub_eq_zero] at h₃
  intro j hj
  simpa only [Saddle.bind,ite_eq_left hj] using congrFun h₃ j

lemma actual (hk : k<N) :
    ∀ᶠ e : State N in 𝓝 (initialPt N k),
      Route (matrix e.1.2) e.1.1 (Finset.univ \ free N k) (arc k e e.1.2) ∧
      Local e.1.2 ∧ 0< mult e.1.2 ∧ (∀ i∈free N k,0<e.2 i) ∧
      (∀ i∈free N k,0<gap k (table e.1.2) (matrix e.1.2) i) := by
  have hn : 0<N := by omega
  have ht : ContDiffAt ℝ ω (fun e : State N => e.1.2) (initialPt N k) := by fun_prop
  have hd : ContDiffAt ℝ ω (fun e : State N => e.1.1) (initialPt N k) := by fun_prop
  have hy : ContDiffAt ℝ ω (fun e : State N => e.2) (initialPt N k) := by fun_prop
  have hm := matrix_cda ht (init_local hn).pos
  have hp : 0< mult (initial N) := sq_pos_of_pos (mul_pos (by norm_num) (wt_pos hn))
  have hq := (proper hk).bright
  have hi : matrix (initialPt N k).1.2=Saddle.diag (share N) := matrix_initial _
  have he := finish_route hm hd rfl (share_pos hn) hi (subset hk) hy hq
  have hu := (mult_cda ht).continuousAt.eventually (lt_mem_nhds hp)
  have hv := hy.continuousAt.eventually (bright_near hq)
  have hg := (gap_cda (table_cda ht) hm k).continuousAt.tendsto
  change Tendsto _ _ (𝓝 (gap k (table (initial N)) (matrix (initial N)))) at hg
  rw [table_initial,matrix_initial] at hg
  exact he.and ((local_near ht (init_local hn)).and (hu.and (hv.and (hg.eventually (bright_near hq)))))

end PL01.Family.Coin.Fixed.Core.Star
