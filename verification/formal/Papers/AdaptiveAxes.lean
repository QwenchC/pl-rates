import Papers.ContinueUnit
/-! A tree which deliberately ignores all noisy readings. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

variable {τ : ℝ}

omit [BorelSpace E] in
theorem passive (n : ℕ) (f : A → E) (hf : Measurable f) :
    ∃ P : Tree E A n, ∀ (F : Smooth E) (B : Type) (_ : MeasurableSpace B)
      (R : B × E → E × B) (a : A) (b : B), play F R P a b=f a := by
  induction n generalizing A with
  | zero => exact ⟨.finish f hf, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (fun z : A × ℝ × E => f z.1) (hf.comp measurable_fst)
    exact ⟨.query (fun _ => 0) measurable_const P,
      fun F B m R a b => hP F B m R (a,F.f 0,(R (b,0)).1) (R (b,0)).2⟩

def approx (F : Smooth E) (τ : ℝ) (v : E) := ((F.f (τ • v)-1)/τ) • v

def sample (F : Smooth E) (τ : ℝ) (U : Fin n → E) := ∑ i,approx F τ (U i)

theorem collect (n k : ℕ) (τ : ℝ) (g : A → E) (hg : Measurable g)
    (U : A → Fin n → E) (hu : ∀ i, Measurable (fun a => U a i)) :
    ∃ P : Tree E A (k+n), ∀ (F : Smooth E) (B : Type) (_ : MeasurableSpace B)
      (R : B × E → E × B) (a : A) (b : B), play F R P a b= -(g a+sample F τ (U a)) := by
  induction n generalizing A with
  | zero =>
    simpa [sample] using passive k (fun a => -g a) hg.neg
  | succ n ih =>
    let f (z : A × ℝ × E) := g z.1+((z.2.1-1)/τ) • U z.1 0
    have hf : Measurable f := (hg.comp measurable_fst).add
      (((measurable_snd.fst.sub measurable_const).div_const τ).smul
        ((hu 0).comp measurable_fst))
    obtain ⟨P,hP⟩ := ih f hf (fun z i => U z.1 i.succ)
      (fun i => (hu i.succ).comp measurable_fst)
    refine ⟨.query (fun a => τ • U a 0) (measurable_const.smul (hu _)) P,
      fun F B m R a b => ?_⟩
    rw [play,hP F B m]
    dsimp only [f,sample,approx]
    rw [Fin.sum_univ_succ,add_assoc]

section
omit [BorelSpace E] [MeasurableSpace E]

omit [FiniteDimensional ℝ E] in
lemma decomposition (g : E) {U : Fin n → E} (hu : Orthonormal ℝ U) (c : Fin n → ℝ) :
    ‖(∑ i,c i • U i)-g‖^2=‖g‖^2-(∑ i,⟪g,U i⟫^2)+∑ i,(c i-⟪g,U i⟫)^2 := by
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,hu.inner_sum,
    real_inner_comm g,inner_sum]
  simp only [real_inner_smul_right,starRingEnd_apply,star_trivial]
  have hi (j : Fin n) : (c j-⟪g,U j⟫)^2=c j*c j-2*(c j*⟪g,U j⟫)+⟪g,U j⟫^2 := by ring
  simp only [hi,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

lemma sample_le {F : Smooth E} (H : Admissible F 1 ℓ) (h0 : F.f 0=1) (ht : 0<τ)
    {U : Fin n → E} (hu : Orthonormal ℝ U) :
    F.f (-sample F τ U) ≤ 1-(∑ i,⟪F.g 0,U i⟫^2)/2+(n:ℝ)*τ^2/8 := by
  apply (unit_zero H _).trans
  unfold sample approx
  rw [decomposition _ hu,unit_energy H,h0]
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (quotient (hu.1 i) ht h0) 2)
  simp only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  linarith only [ha]
end

end PL01.Family.Relative.OneQuery.Haar.Many
