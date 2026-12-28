import Papers.NoiseMix
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma conic (F : Valid c A) (G : Valid d D) (hc : 0≤c) (hd : 0≤d)
    (hs : 0≤ s) (ht : 0≤ t) (hr : 0≤r) (he : r^4≤ s*A.T+t*D.T) :
    Valid (s*c+t*d) (mix s t r A D) := by
  refine ⟨add_nonneg (mul_nonneg hs F.cost) (mul_nonneg ht G.cost),
    add_nonneg (mul_nonneg hs F.extra) (mul_nonneg ht G.extra),hr,he,
    mix_disk hs ht hc hd F.disk G.disk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨add_nonneg (mul_nonneg hs (F.pos i hi).1) (mul_nonneg ht (G.pos i hi).1),sqrt_nonneg _,
      add_nonneg (mul_nonneg hs (F.pos i hi).2.2) (mul_nonneg ht (G.pos i hi).2.2)⟩
  · intro i hi
    have f := F.goal i hi
    have g := G.goal i hi
    unfold Target at *
    simp only [mix,mixR,csq hs ht]
    linear_combination s*f+t*g
  · exact fun i hi j hj => mix_cross hs ht (F.cross i hi j hj) (G.cross i hi j hj)
  · intro j hj
    rw [mix_far]
    exact mix_cross hs ht (F.far j hj) (G.far j hj)
  · exact fun _ _ => sqrt_nonneg _
  · intro v hv
    simp only [mix,mixT]
    linear_combination s*F.rate v hv+t*G.rate v hv
  · intro v hv
    simp only [mix,mixT,csq hs ht]
    linear_combination s*F.tip v hv+t*G.tip v hv
  · intro v hv w hw
    simp only [mix,mixT,sub_sq,csq hs ht]
    linear_combination s*F.step v hv w hw+t*G.step v hv w hw+
      prod_mix hs ht (A.turn w).r (D.turn w).r (A.turn v).r (D.turn v).r
  · intro v hv
    rw [mix_bend hs ht]
    exact add_nonneg (mul_nonneg hs (F.floor v hv)) (mul_nonneg ht (G.floor v hv))
  intro v hv j hj
  rw [mix_bend hs ht]
  exact mix_cross hs ht (F.source v hv j hj) (G.source v hv j hj)

lemma score_mix (s t r c d : ℝ) (A D : Plan) :
    score (s*c+t*d) (mix s t r A D)=s*score c A+t*score d D+L*(r-s*A.root-t*D.root) := by
  simp only [score,gain,mix]
  ring

end PL01.Family.Coin.Noise
