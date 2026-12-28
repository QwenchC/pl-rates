import Papers.ShaleRisk
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

lemma Guard.estimate (G : Guard F A p ε r) (hp : PL01.Family.Valid p 0) (h : Room ε δ ν) :
    r-50*ν≤V p δ := by
  obtain ⟨U,hU,hu⟩ := selection G
  obtain ⟨m,_,hm⟩ := dimension h.n (half_pos h.n)
  have hd : finrank ℝ (Coin.Finite.Space (m+4))=m+4 := by simp [Coin.Finite.Space]
  obtain ⟨J⟩ := Lift.frame (D:=Base) (E:=Coin.Finite.Space (m+4)) (by rw [hd];simp [Base])
  let D : Design (Coin.Finite.Space (m+4)) p ε r := ⟨⟨F,A,G,U,hU,hu⟩,J⟩
  exact (D.dim_bound hp h hm hd).trans (in_dimension (m+4) p δ)

/-- Any four-dimensional obstruction on the line of the first answer with
strictly smaller relative error survives arbitrary adaptive randomized queries. -/
theorem Guard.lower (G : Guard F A p ε r) (hp : PL01.Family.Valid p 0)
    (he : 0≤ε) (hi : ε<δ) : r≤V p δ := by
  have hc : ContinuousAt (fun ν : ℝ => ε+(2+ε)*8*ν) 0 := by fun_prop
  have hh := (hc.eventually (gt_mem_nhds (show ε+(2+ε)*8*0<δ by simpa using hi))).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hx : Tendsto (fun ν : ℝ => r-50*ν) (𝓝[>] 0) (𝓝 r) := by
    simpa using (show Continuous (fun ν : ℝ => r-50*ν) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  apply le_of_tendsto hx
  filter_upwards [hh,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/8)] with ν hs hv
  exact G.estimate hp ⟨he,hv.1,hv.2.le,le_of_lt hs⟩

end PL01.Family.Coin.Noise.OracleGame.Hidden
