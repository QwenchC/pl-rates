import Papers.PositiveDual
/-! Cumulative wall charges and complementarity on compact time intervals. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction
open scoped Classical
namespace Dual
variable (D : Dual P δ X L)

def μ : Readout ι P.T →ₗ[ℝ] ℝ where
  toFun w := -D.F (0,w)
  map_add' x y := by
    rw [show ((0:E),x+y)=((0:E),x)+(0,y) by simp,map_add,neg_add]
  map_smul' b x := by rw [show ((0:E),b • x)=b • ((0:E),x) by simp,map_smul];simp

omit [Fintype ι] in
lemma pos {w : Readout ι P.T} (h : ∀ j, 0 ≤ w j) : 0 ≤ D.μ w := by
  have he := D.supports X L D.best.pilot w (fun j => by
    unfold Arena.lin
    have hs := D.best.clears j.lab j.pt j.atTime
    rw [sub_self,inner_zero_right];linarith [h j])
  rw [D.best.hit,sub_self,sub_self] at he
  exact neg_nonneg.mpr he

omit [Fintype ι] in
lemma mono {w v : Readout ι P.T} (h : ∀ j, w j ≤ v j) : D.μ w ≤ D.μ v := by
  apply sub_nonneg.mp;rw [← map_sub];exact D.pos (fun j => sub_nonneg.mpr (h j))

def flag (i : ι) (t : ℝ) : Readout ι T :=
  ofNormedAddCommGroup (fun j : Tick ι T => if i=j.lab ∧ j.pt<t then 1 else 0)
    continuous_of_discreteTopology 1 (fun j => by split <;> norm_num)

omit [Fintype ι] in
lemma flag_gap (i : ι) (hst : s ≤ t) (j : Tick ι T) :
    ((flag i t-flag i s) : Readout ι T) j =
      if i=j.lab ∧ s ≤ j.pt ∧ j.pt<t then 1 else 0 := by
  change (if i=j.lab ∧ j.pt<t then (1:ℝ) else 0)-(if i=j.lab ∧ j.pt<s then 1 else 0) = _
  by_cases hi : i=j.lab
  · simp only [hi,true_and]
    split_ifs <;> first | norm_num1;done | grind
  simp [hi]

def mass (t : ℝ) (i : ι) := D.μ (flag i t)
omit [Fintype ι] in
lemma grows : Monotone D.mass := by
  intro s t hst i
  apply sub_nonneg.mp
  unfold mass;rw [← map_sub]
  apply D.pos;intro j;rw [flag_gap i hst];split <;> norm_num

omit [Fintype ι] in
lemma lost (i : ι) (hst : s ≤ t) (hr : 0 < r)
    (h : ∀ q ∈ Icc s t, q ∈ Icc (0:ℝ) P.T → P.slack i q (X q) ≤ δ-r) :
    D.mass t i=D.mass s i := by
  let w : Readout ι P.T := (-r) • (flag i t-flag i s)
  have he := D.supports X L D.best.pilot w (fun j => by
    rw [Arena.lin,sub_self,inner_zero_right,add_zero]
    change _ ≤ -r*((flag i t-flag i s) : Readout ι P.T) j
    rw [flag_gap i hst]
    split
    · next hi =>
      have hv := h j.pt ⟨hi.2.1,hi.2.2.le⟩ j.atTime
      rw [hi.1] at hv;linarith
    linarith [D.best.clears j.lab j.pt j.atTime])
  rw [D.best.hit,sub_self,sub_self] at he
  have hn : 0 ≤ D.μ w := neg_nonneg.mpr he
  rw [show w=(-r) • (flag i t-flag i s) by rfl,map_smul,map_sub,smul_eq_mul,neg_mul] at hn
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right (neg_nonneg.mp hn) hr))
    (D.grows hst i)

omit [Fintype ι] in
lemma charged {i : ι} (hs : s ∈ Icc (0:ℝ) P.T) (ht : t ∈ Icc (0:ℝ) P.T)
    (hst : s ≤ t) (hi : D.mass s i < D.mass t i) :
    ∃ q ∈ Icc s t, P.slack i q (X q)=δ := by
  have hsub := Icc_subset_Icc hs.1 ht.2
  have hc : ContinuousOn (fun q => P.slack i q (X q)) (Icc s t) := by
    have hc := D.best.pilot.cont.mono hsub
    unfold Arena.slack;fun_prop
  obtain ⟨q,hq,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hc
  refine ⟨q,hq,le_antisymm (D.best.clears _ _ (hsub hq)) ?_⟩
  by_contra! hn
  apply hi.ne (D.lost i hst (sub_pos.mpr hn) ?_).symm
  intro z hz _
  rw [sub_sub_cancel]
  exact hm hz

end Dual

end PL01.Family.Interp.Billiard
