import Papers.FlintTerminal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

theorem end_arc (K : Couple N k) : Nonempty (Tail K) := by
  obtain ⟨w,Y,hY,h₀,ht⟩ := terminal_order K
  have hn := K.hn
  let C := K.test.center
  have hw : w.val≠[] := by
    obtain ⟨j,hj⟩ := exists_free hn k
    have h := (w.mem j).mpr hj
    intro he
    rw [he] at h
    exact List.not_mem_nil h
  let P := fun t => piece (share N) w (Y t)
  have hp (j : Ix N) (hj : j∈w.val) : 0<P 0 j := by
    rw [show P 0=piece (share N) w (origin N k) by rw [←h₀]]
    have hi := (w.mem j).mp hj
    rw [piece,ite_eq_left hi]
    have h₁ : 0<∑ l,share N l*minor w (origin N k) j l := by
      refine sum_pos' (fun l _ => mul_nonneg (C.wt l).le ?_) ⟨j,mem_univ _,
        mul_pos (C.wt j) (by simp [minor,hi,C.bright _ hi])⟩
      unfold minor
      split_ifs with hl
      · exact (C.bright _ hl).le
      · exact (C.bright _ hi).le
      exact le_rfl
    exact sqrt_pos.mpr (div_pos (by positivity) (sum_pos (fun l _ => C.wt _) univ_nonempty))
  have hr : Saddle.regular (K.mat 0) Finset.univ := by rw [K.matrix0];exact regular_diag C.wt _
  have hm : 0<Saddle.mass (K.mat 0) := by rw [K.matrix0,mass_seed K.npos];norm_num
  have hy : ∀ j,ContDiffAt ℝ ω (fun t => P t j) 0 :=
    piece_cda C.wt hY (by rw [h₀];exact C.bright) w
  obtain ⟨B,L,hb,hl,hp',hs,he,h⟩ := tail_data (Q:=K.mat) (T:=id) (Y:=P)
    (A₀:=fun t => launch (K.mat t)) K.mat_cda contDiffAt_id rfl hy C.wt
    K.matrix0 (w.ok C.proper) hw hp (launch_cda K.mat_cda hr hm)
    (by rw [K.matrix0];rfl) (by rw [K.matrix0];rfl)
  rw [w.property.2] at he h
  refine ⟨B,L,hb,hl,hp',hs,?_⟩
  have hu : ∀ᶠ t in 𝓝 (0:ℝ),∀ j∈Star.free N k,0<Y t j :=
    hY.continuousAt.eventually (bright_near (by rw [h₀];exact C.bright))
  have hv := ((hr.event (Q:=K.mat) K.mat_cda).and
    ((mass_cda K.mat_cda hr).continuousAt.eventually (lt_mem_nhds hm))).and
    (hu.and (hl.continuousAt.eventually (lt_mem_nhds hp')))
  filter_upwards [ht,h.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds]
    with t ht h ho
  obtain ⟨⟨r,m⟩,u,l⟩ := ho
  have hd : Decr (P t) w.val := by
    rw [show P t=duration (share N) (pin (Star.free N k) (Y t)) from piece_eq _ ht.1 u]
    exact (pin_order ht.1).duration C.wt
  obtain ⟨hs,lg⟩ := h (.start r m) hd (fun j _ => by unfold P piece;split <;> positivity)
  have eq : K.row t=fly (K.mat t) t (group N k) (B t) (L t) := ht.2.trans (he t)
  exact ⟨eq,hs,lg,l.le,(congrArg Jet.t eq).ge⟩

end PL01.Family.Coin.Fixed.Core.Star.Fair
