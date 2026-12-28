import Papers.TransferFrame
/-! Strict positivity from monotonicity of the product of the scaled components. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

lemma rise {u : ℝ → ℝ} (hab : a<b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t∈Ioo a b, ∃ d, HasDerivAt u d t ∧ 0<d) : u a<u b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc _ (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc]
  intro t ht
  obtain ⟨_,h,d⟩ := hd t ht
  rwa [h.deriv]

lemma raise_on {u : ℝ → ℝ} (hab : a<b) (ha : |a|<1) (hb : |b|<1)
    (hc : ∀ t : ℝ, |t|<1 → ContinuousAt u t)
    (hd : ∀ t∈Ioo a b, ∃ d, HasDerivAt u d t ∧ 0<d) : u a<u b :=
  rise hab (fun t ht => (hc t (inside ha hb ht)).continuousWithinAt) hd

namespace Frame
variable (L : Frame p ℓ)
include L

lemma nonsing (U : Run p ℓ X Y) (ha : |a|<1) (ht : |t|<1)
    (he : 0<X a+Y a) : X t≠0 ∨ Y t≠0 := by
  by_contra! h
  have h1 := U.wronski L.snd ht az
  have h2 := L.fst.wronski U ht az
  simp only [h.1,h.2,L.b0,L.d0,L.c0,L.a0,zero_mul,mul_zero,one_mul,mul_one,sub_zero,sub_self]
    at h1 h2
  obtain ⟨h3,h4⟩ := L.formula U ha
  rw [h3,h4,← h1,← h2] at he
  simp at he

lemma pos (U : Run p ℓ X Y) (ha : |a|<1) (ht : |t|<1) (hx : 0≤X a) (hy : 0≤Y a)
    (he : 0<X a+Y a) (hat : a<t) : 0<X t ∧ 0<Y t := by
  have prod (b : ℝ) (hb : |b|<1) (hab : a<b) : 0<X b*Y b := by
    refine lt_of_le_of_lt (mul_nonneg hx hy) (raise_on (u:=fun t => X t*Y t) hab ha hb
      (fun t h => ((U.dx t h).mul (U.dy t h)).continuousAt) ?_)
    intro v hv
    have hv' := inside ha hb (Ioo_subset_Icc_self hv)
    refine ⟨_,(U.dx v hv').mul (U.dy v hv'),?_⟩
    have hh := bp L.lt hv'
    have hp := mul_pos L.hp (cp L.lt hv')
    rw [show Transfer.B ℓ v*Y v*Y v+X v*(p*Transfer.C ℓ v*X v)=
      Transfer.B ℓ v*(Y v)^2+p*Transfer.C ℓ v*(X v)^2 by ring]
    rcases L.nonsing U ha hv' he with j|j <;> positivity
  rcases mul_pos_iff.mp (prod t ht hat) with g|g
  · exact g
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc' hat.le
    (f:=fun i => X i+Y i)
    (fun i h => ((U.dx i (inside ha ht h)).add (U.dy i (inside ha ht h))).continuousAt.continuousWithinAt)
    (show (0:ℝ)∈Icc (X t+Y t) (X a+Y a) from ⟨by linarith [g.1,g.2],he.le⟩)
  change X s+Y s=0 at es
  have hh : a<s := hs.1.lt_of_ne (by rintro rfl;linarith)
  nlinarith [prod s (inside ha ht hs) hh,sq_nonneg (X s-Y s),congrArg (· ^ 2) es]

omit L in
lemma increase (U : Run p ℓ X Y) (P : Frame p ℓ) (ha : |a|<1) (ht : |t|<1)
    (hx : 0≤X a) (hy : 0≤Y a) (he : 0<X a+Y a) (hat : a<t) : X a<X t ∧ Y a<Y t := by
  constructor
  · apply raise_on hat ha ht (fun i h => (U.dx i h).continuousAt)
    intro v hv
    have hi := inside ha ht (Ioo_subset_Icc_self hv)
    exact ⟨_,U.dx _ hi,mul_pos (bp P.lt hi) (P.pos U ha hi hx hy he hv.1).2⟩
  apply raise_on hat ha ht (fun i h => (U.dy i h).continuousAt)
  intro v hv
  have hi := inside ha ht (Ioo_subset_Icc_self hv)
  exact ⟨_,U.dy _ hi,mul_pos (mul_pos P.hp (cp P.lt hi)) (P.pos U ha hi hx hy he hv.1).1⟩

lemma positive (hz : 0<z) (hu : z<1) : 1<L.A z ∧ 0<L.B z ∧ 0<L.C z ∧ 1<L.D z := by
  have he : |z|<1 := (abs_of_pos hz).trans_lt hu
  have h := increase L.fst L az he (by simp [L.a0]) (by simp [L.c0]) (by simp [L.a0,L.c0]) hz
  have g := increase L.snd L az he (by simp [L.b0]) (by simp [L.d0]) (by simp [L.b0,L.d0]) hz
  rw [L.a0,L.c0] at h
  rw [L.b0,L.d0] at g
  exact ⟨h.1,g.1,h.2,g.2⟩
end Frame
end PL01.Family.PG.Transfer
