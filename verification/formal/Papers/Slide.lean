import Papers.StageBarrier
/-! On a positive-duration controlled interval the squared transverse
normal falls affinely in squared physical time. -/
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

structure Slide (A : E × ℝ) (a b : ℝ) : Prop extends H.Moving a b where
  held : H.Holds A a b
  dur : H.τ a < H.τ b

def aux (A : E × ℝ) (s : ℝ) := H.n A.1 s-(P.a*H.τ s) • H.V s

namespace Slide
variable {H : Trace P δ} (G : H.Slide A a b)
include G

lemma lt : a < b := G.ord.lt_of_ne (fun h => G.dur.ne (congrArg H.τ h))
lemma sub : Icc a b ⊆ H.I := G.toMoving.inside
lemma tau_pos : 0 < H.τ b :=
  (H.range (G.sub (left_mem_Icc.mpr G.ord))).1.trans_lt G.dur

variable [FiniteDimensional ℝ E]
lemma on : ∀ᵐ s : ℝ, s ∈ Ioo a b →
    ⟪H.n A.1 s,H.V s⟫=P.a*H.τ s ∧ ‖H.aux A s‖^2=H.budget A s ∧
    H.budget A s*H.σ s=(P.a-P.l)*H.R s*H.ρ s ∧
    deriv H.U s=H.σ s • H.n A.1 s := by
  filter_upwards [G.held,H.jets] with s he hj hs
  obtain ⟨hp,hc,hd⟩ := he hs
  have J := hj (G.toMoving.open_in hs)
  have hw := G.move s hs
  have hi := J.aligned G.balance hw hp
  rw [base,hc] at hi
  have hq := J.balance G.balance hw hp
  rw [budget,hd] at hq
  refine ⟨hi,?_,hq,by rw [J.priced hp,base,hc]⟩
  have hn := H.norm_n (H.center s) s
  rw [J.active hp,show ‖(H.center s).1‖^2-2*P.l*((H.center s).2-δ)=H.D A from hd,hc] at hn
  rw [aux,norm_sub_sq_real,real_inner_smul_right,hi,norm_smul,H.normV hw,mul_one,
    Real.norm_eq_abs,sq_abs,hn,budget]
  ring

lemma orth (hs : s ∈ Ioo a b) :
    ⟪H.n A.1 s,H.V s⟫=P.a*H.τ s ∧ ‖H.aux A s‖^2=H.budget A s := by
  have ht := H.ct.mono (Ioo_subset_Icc_self.trans G.sub)
  have hy := H.cy.mono (Ioo_subset_Icc_self.trans G.sub)
  have hu := H.cu.mono (Ioo_subset_Icc_self.trans G.sub)
  have hv : ContinuousOn H.V (Ioo a b) := by
    unfold V direction;exact (hu.norm.inv₀ (fun r hr => (H.rpos (G.move r hr)).ne')).smul hu
  have hn : ContinuousOn (H.n A.1) (Ioo a b) := by unfold n;fun_prop
  constructor
  · apply Measure.eqOn_Ioo_of_ae_eq volume
      (f:=fun r => ⟪H.n A.1 r,H.V r⟫) (g:=fun r => P.a*H.τ r) _ (hn.inner hv) (by fun_prop) hs
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (G.on.mono fun r h hr => (h hr).1)
  apply Measure.eqOn_Ioo_of_ae_eq volume
    (f:=fun r => ‖H.aux A r‖^2) (g:=H.budget A) _ (by unfold aux;fun_prop)
    (by unfold budget;fun_prop) hs
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (G.on.mono fun r h hr => (h hr).2.1)

lemma bound : P.a*(P.a-P.l)*(H.τ b)^2 ≤ H.D A := by
  have ht := H.ct.mono G.sub
  have hc : ContinuousOn (H.budget A) (Icc a b) := by unfold budget;fun_prop
  have he : EqOn (H.budget A) (fun r => max 0 (H.budget A r)) (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq volume G.lt.ne _ hc (by fun_prop)
    refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_on (Eventually.of_forall ?_))
    intro t ht
    exact (max_eq_right ((sq_nonneg _).trans_eq (G.orth ht).2)).symm
  exact sub_nonneg.mp ((le_max_left _ _).trans_eq (he (right_mem_Icc.mpr G.ord)).symm)

lemma pos : 0 < H.D A := lt_of_lt_of_le
  (mul_pos (mul_pos (P.hl.trans_lt P.ha) (sub_pos.mpr P.ha))
    (pow_pos G.tau_pos _)) G.bound

end Slide

end Trace

end PL01.Family.Interp.Billiard
