import Papers.Circle
/-! Empty active list gives straight motion, including when the auxiliary clock is not smooth. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}
open Anchor (bar)
namespace Stage
variable {H : Trace P δ} (G : H.Stage a b Λ)
include G
variable [FiniteDimensional ℝ E]


lemma still (hh : Λ=∅) (hu : u ∈ Icc a b) : H.U a=H.U u := by
  apply (H.LU.sub G.lo (hu.2.trans G.hi)).constant hu.1
  filter_upwards [G.covers,H.jets] with s hc hj hs
  have hi := Ioo_subset_Ioo (le_refl a) hu.2 hs
  have J := hj (G.toMoving.open_in hi)
  have hn : H.σ s=0 := J.sum_nn.eq_or_lt.elim Eq.symm (fun hp => by
    have h := hc hi hp
    simp [hh] at h)
  simpa only [J.zero_price hn] using J.price

lemma drift (hh : Λ=∅) (hu : u ∈ Icc a b) :
    H.Y u-H.Y a=(H.τ u-H.τ a) • H.V a := by
  have hr := (H.LY.pair H.Lτ).compose (fun w => w.1-w.2 • H.V a) (by intro s _;fun_prop)
  have e : H.Y a-H.τ a • H.V a=H.Y u-H.τ u • H.V a := by
    apply (hr.sub G.lo (hu.2.trans G.hi)).constant hu.1
    filter_upwards [H.jets] with s hj hs
    have hi := Ioo_subset_Ioo (le_refl a) hu.2 hs
    have J := hj (G.toMoving.open_in hi)
    have he : H.V s=H.V a := congrArg direction (G.still hh (Ioo_subset_Icc_self hi)).symm
    have hy := J.follows (G.move s hi)
    rw [he] at hy
    simpa only [sub_self] using! hy.sub (J.tau.smul_const (H.V a))
  rw [sub_smul,sub_eq_iff_eq_add.mp e];abel

lemma straight (hh : Λ=∅) (hd : H.τ a < H.τ b) :
    ‖H.V a‖=1 ∧ ∀ t ∈ Icc (H.τ a) (H.τ b), H.X t-H.X (H.τ a)=(t-H.τ a) • H.V a := by
  constructor
  · obtain ⟨s,h⟩ := exists_between (G.ord.lt_of_ne (fun e => hd.ne (congrArg H.τ e)))
    have he : H.V a=H.V s := congrArg direction (G.still hh (Ioo_subset_Icc_self h))
    exact he ▸ H.normV (G.move s h)
  intro t ht
  obtain ⟨u,hu,rfl⟩ := H.onto (G.toMoving.inside (left_mem_Icc.mpr G.ord))
    (G.toMoving.inside (right_mem_Icc.mpr G.ord)) G.ord ht
  exact G.drift hh hu

end Stage

end Trace

end PL01.Family.Interp.Billiard
