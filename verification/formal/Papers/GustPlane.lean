import Papers.NoiseDet
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C D P Q U Y Z T R G H f o i j : E}

/-! VI §4. A supporting affine minorant on an output subspace.
Separation works directly, including when the infimum is not attained. -/

def Minor (F : Smooth E) (h : ℝ) (C : E) : Prop :=
  ∀ x, h-⟪C,x⟫ ≤ F.f x

theorem output_support (hf : Strong F 0) (hs : ∀ y∈V,h ≤ F.f y) :
    ∃ C, Minor F h C ∧ ∀ y∈V, ⟪C,y⟫=0 := by
  let s : Set (E × ℝ) := {p | F.f p.1-h < p.2}
  let t : Set (E × ℝ) := {p | p.1∈V ∧ p.2=0}
  have hc : Convex ℝ s := by
    intro p hp q hq u v hu hv huv
    have e := ((convex_equiv F).mp hf).2 (mem_univ p.1) (mem_univ q.1) hu hv huv
    change F.f p.1-h < p.2 at hp
    change F.f q.1-h < q.2 at hq
    change F.f (u • p.1+v • q.1) - h < u*p.2+v*q.2
    simp only [smul_eq_mul] at e
    rcases hu.eq_or_lt with hx|hx
    · subst u
      rw [zero_add] at huv
      subst v
      simpa using hq
    linarith only [e,mul_lt_mul_of_pos_left hp hx,mul_le_mul_of_nonneg_left hq.le hv,
      congrArg (· * h) huv]
  have ho : IsOpen s := isOpen_lt ((F.cont_f.comp continuous_fst).sub continuous_const)
    continuous_snd
  have ht : Convex ℝ t := by
    intro p hp q hq u v _ _ _
    exact ⟨V.add_mem (V.smul_mem u hp.1) (V.smul_mem v hq.1),
      by change u*p.2+v*q.2=0;rw [hp.2,hq.2];ring⟩
  have disj : Disjoint s t := by
    apply disjoint_left.mpr
    intro p hp ep
    change F.f p.1-h<p.2 at hp
    linarith only [hp,ep.2,hs p.1 ep.1]
  obtain ⟨f,b,f₁,f₂⟩ := geometric_hahn_banach_open hc ho ht disj
  let L := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c := f (0,1)
  have split (x : E) (r : ℝ) : f (x,r) = L x+r*c := by
    change f (x,r)=f (x,0)+r*f (0,1)
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  have hb : b ≤ 0 := (f₂ 0 ⟨V.zero_mem,rfl⟩).trans_eq (map_zero f)
  have hL (x : E) (hx : x∈V) : L x = 0 := by
    by_contra ne
    let u := (b-1)/L x
    have hu : b ≤ L (u • x) := f₂ (u • x,0) ⟨V.smul_mem _ hx,rfl⟩
    rw [map_smul,smul_eq_mul,show u*L x=b-1 from div_mul_cancel₀ _ ne] at hu
    linarith
  have hn : c<0 := by
    have e := f₁ (0,F.f 0-h+1) (show F.f 0-h < F.f 0-h+1 by linarith)
    rw [split,map_zero,zero_add] at e
    exact neg_of_mul_neg_right (e.trans_le hb) (by linarith only [hs 0 V.zero_mem])
  let C := (InnerProductSpace.toDual ℝ E).symm (c⁻¹ • L)
  have hC (x : E) : ⟪C,x⟫ = c⁻¹*L x := by
    unfold C;rw [InnerProductSpace.toDual_symm_apply];rfl
  refine ⟨C,?_,fun y hy => by rw [hC,hL y hy,mul_zero]⟩
  intro x
  have bound : L x+(F.f x-h)*c ≤ 0 := by
    have hv : Continuous (fun r : ℝ => L x+r*c) := by fun_prop
    apply le_of_tendsto (hv.continuousAt (x:=F.f x-h) |>.continuousWithinAt (s:=Ioi (F.f x-h)) |>.tendsto)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← split]
    exact (f₁ (x,r) hr).le.trans hb
  rw [hC]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr hn)
  have h0 : c*(c⁻¹*L x)=L x := by rw [← mul_assoc,mul_inv_cancel₀ hn.ne,one_mul]
  linarith only [bound,h0]

end PL01.Family.Coin.Noise.Growth
