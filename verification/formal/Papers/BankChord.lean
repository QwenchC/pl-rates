import Papers.WeaveSharp
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

lemma geometric (ha : 0≤a) (hb : 0≤b) (hs : s^2=a*b)
    (hr : 0≤r) (ht : r^2=(1-y^2+y^2*a)*(1-y^2+y^2*b)) (hy : y^2≤1) :
    1-y^2+y^2*s≤r := by
  apply le_of_sq_le_sq _ hr
  rw [ht]
  have h : 2*s≤a+b := by
    nlinarith only [hs,ha,hb,sq_nonneg (a-b)]
  have hw := sub_nonneg.mpr hy
  linear_combination y^2*(1-y^2)*h+y^4*hs

lemma chord (ht : t∈B.arcSet) :
    1-(t/B.z)^2+(t/B.z)^2*R ℓ B.z≤R ℓ t := by
  have he := B.run.inside_arc ht
  apply geometric (wpos B.run.right).le (npos B.run.lt B.run.right).le
    (Cutoff.R_sq B.run.lt B.run.right) (Rp B.run.lt he).le
  · rw [Cutoff.R_sq B.run.lt he]
    have hz := B.run.hz
    unfold w n
    field_simp
    ring
  nlinarith only [(Mirror.Weave.yp ht).1,(Mirror.Weave.yp ht).2]

lemma cant (ht : t∈B.arcSet) (hg : 3/5≤gamma ℓ B.z) :
    t/B.z-t^2≤gamma ℓ B.z*R ℓ t := by
  have hh := Mirror.Weave.yp ht
  have he : 0≤1-(t/B.z)^2 := by nlinarith only [hh.1,hh.2]
  have hp := gp B.run.lt B.run.right
  have h0 := Orbit.gamma_R B.run.lt B.run.right
  rw [w] at h0
  have h1 := congrArg (fun x => (t/B.z)^2*x) h0
  have h2 := Mirror.Weave.rewrite_t B t
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (chord ht) hp.le,
    mul_le_mul_of_nonneg_right hg he,he,sq_nonneg (1-t/B.z)]

lemma Q_nn (ht : t∈B.arcSet) : 0≤Q B.S B.F t := by
  have h := B.run.nn t ht
  rcases le_total t 0 with he|he
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg he h.2).trans h.1)
  have hs : Icc 0 t ⊆ B.arcSet :=
    Icc_subset_Icc (neg_nonpos.mpr B.run.hz.le) ht.2
  have hh : 0≤Q B.S B.F 0 := by
    simpa [Q] using (B.run.nn 0 (zero_mem B)).1
  apply hh.trans
  refine increase he (fun _ hx =>
    (B.run.dQ (B.run.inside_arc (hs hx))).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hi := hs (Ioo_subset_Icc_self hx)
  exact ⟨_,B.run.dQ (B.run.inside_arc hi),div_nonneg
    (mul_nonneg (mul_nonneg (sub_pos.mpr B.run.hu).le hx.1.le) (B.run.nn _ hi).1)
    (wpos (B.run.inside_arc hi)).le⟩

end PL01.Family.PG.Transfer.Seed.Bank
