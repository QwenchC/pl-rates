import Papers.FanMixture
/-! Paper IV. A compactness argument for active directional slopes. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

open Metric
variable {S : Set R2} {d n g : R2} {m : ℝ}


lemma select_active {D : Type*} [TopologicalSpace D] {s : Set D} (hs : IsCompact s)
    {f g : D → ℝ} {k : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : ∀ x ∈ s, f x ≤ m)
    (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x ∈ s, m+t*b ≤ f x+t*g x+t^2*k) :
    ∃ x ∈ s, f x=m ∧ b ≤ g x := by
  classical
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  let U : Filter ℝ := F
  have hu : U ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have : NeBot U := by unfold U;infer_instance
  let H := fun (t : ℝ) (x : D) => x ∈ s ∧ m+t*b ≤ f x+t*g x+t^2*k
  obtain ⟨_,d,_⟩ := hi.exists
  let a := fun t => if h : ∃ x,H t x then Classical.choose h else d
  have ha : ∀ᶠ t in U,H t (a t) := by
    filter_upwards [hi.filter_mono hu] with t ht
    change ∃ x,H t x at ht
    simp only [a,dite_eq_left ht]; exact Classical.choose_spec ht
  have ht : (↑(Ultrafilter.map a F) : Filter D) ≤ 𝓟 s := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr (ha.mono fun t h => h.1)
  obtain ⟨x,hx,hc'⟩ := hs.ultrafilter_le_nhds _ ht
  have h : Tendsto a U (𝓝 x) := hc'
  have ht' : Tendsto (fun t => t) U (𝓝 0) := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hf' := (hf.tendsto x).comp h
  have hg' := (hg.tendsto x).comp h
  refine ⟨x,hx,(hc x hx).antisymm ?_,?_⟩
  · have hh := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=m) |>.add (ht'.mul_const b))
      ((hf'.add (ht'.mul hg')).add ((ht'.pow 2).mul_const k)) (ha.mono fun t h => h.2)
    simpa using hh
  have hp : ∀ᶠ t in U, 0<t := hu self_mem_nhdsWithin
  have hh := ge_of_tendsto (hg'.add (ht'.mul_const k)) (by
    filter_upwards [ha,hp] with t h h0
    change b ≤ g (a t)+t*k
    apply le_of_mul_le_mul_left _ h0
    linarith only [h.2,hc _ h.1])
  simpa using hh

def peak (S : Set R2) (n : R2) := sSup ((fun x => ⟪n,x⟫) '' S)

lemma reaches (hs : IsCompact S) (hn : S.Nonempty) (d : R2) :
    ∃ x ∈ S, ⟪d,x⟫=peak S d :=
  (hs.image (by fun_prop : Continuous (fun x : R2 => ⟪d,x⟫))).sSup_mem (hn.image _)

lemma under (hs : IsCompact S) (hg : g ∈ S) (n : R2) :
    ⟪n,g⟫ ≤ peak S n := le_csSup
  (hs.bddAbove_image (by fun_prop : ContinuousOn (fun x : R2 => ⟪n,x⟫) S)) (mem_image_of_mem _ hg)

lemma bottom (hs : IsCompact S) (hn : S.Nonempty) :
    ∃ n : R2,‖n‖=1 ∧ ∀ d : R2,peak S n*‖d‖ ≤ peak S d := by
  have h0 : LowerSemicontinuous (peak S) := by
    intro x y hxy
    obtain ⟨z,hz,he⟩ := reaches hs hn x
    rw [← he] at hxy
    have hc : Continuous (fun x : R2 => ⟪x,z⟫) := by fun_prop
    exact ((hc.tendsto x).eventually (lt_mem_nhds hxy)).mono fun t ht =>
      lt_of_lt_of_le ht (under hs hz t)
  have h1 : (sphere (0:R2) 1).Nonempty :=
    ⟨!₂[1,0],by simp [EuclideanSpace.norm_eq,Fin.sum_univ_two]⟩
  obtain ⟨n,hn',hm⟩ := (h0.lowerSemicontinuousOn _).exists_isMinOn h1 (isCompact_sphere _ _)
  refine ⟨n,by simpa using hn',?_⟩
  intro d
  by_cases hd : d=0
  · obtain ⟨z,_,he⟩ := reaches hs hn d
    rw [← he,hd,inner_zero_left,norm_zero,mul_zero]
  have he : ‖d‖⁻¹ • d ∈ sphere (0:R2) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  obtain ⟨z,hz,hk⟩ := reaches hs hn (‖d‖⁻¹ • d)
  apply le_trans (mul_le_mul_of_nonneg_right (hm he) (norm_nonneg d))
  rw [← hk,real_inner_smul_left,mul_comm _ ‖d‖,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd),
    one_mul]
  exact under hs hz d

end PL01.Family.PG.Fan
