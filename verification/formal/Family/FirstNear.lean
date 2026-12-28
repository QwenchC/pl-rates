import Family.SelectModel
import Family.Obstruction
/-! Shortest-step line minimizers in original units. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

theorem choice_sharp (κ : Param) (hm : 0 < κ.m) (hi : κ.Xi ≤ 1) :
    LineSharp κ.p κ.lower (starStep κ) (rho κ (starZ κ)^2) := by
  let C := zig κ
  let T := (C.chain axes).trace
  obtain ⟨k,hk,he⟩ := (C.chain axes).endpoint
  refine ⟨C.model axes,C.iteratePt axes,
    ⟨T.objective_pl,T.objective_lower,T.objective_nn,⟨k.1,T.zero_at_end hk he⟩⟩,?_,?_⟩
  · rw [C.value]
    have ha := κ.ha
    positivity
  intro i
  refine ⟨?_,?_,?_⟩
  · rw [step,(C.hit axes i).1,starStep,C.step_relation]
  · rw [C.value,C.value,pow_succ']
    ring
  exact Choice.lineUnique κ axes hm hi i

open Remote
variable {L μ ν f₀ : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {x y : E}

lemma run_sharp (H : Range L μ ν) (hi : optimal L μ ν ∈ I)
    (hs : LineSharp (μ/L) (ν/L) (bestStep (μ/L) (ν/L)) (lineRate L μ ν)) :
    Run Plane L μ ν (lineRate L μ ν) I := by
  obtain ⟨F,x,A,hx,hh⟩ := hs
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,scale_obj hL A.pl A.nn,scale_lower hL A.lower,⟨u,by rw [hu,mul_zero]⟩,
    mul_pos hL hx,?_⟩
  intro i
  have he : x (i+1) = gd (optimal L μ ν) (fun v => L • F.g v) (x i) := by
    rw [unscale hL,optimal,div_mul_cancel₀ _ hL.ne']
    exact (hh i).1
  constructor
  · intro y
    constructor
    · rintro ⟨t,_,ht,hmin⟩
      have ht' := hmin _ hi
      rw [← he] at ht'
      rw [ht,unscale hL] at ht' ⊢
      exact (hh i).2.2 _ (le_of_mul_le_mul_left ht' hL)
    rintro rfl
    refine ⟨_,hi,he,?_⟩
    intro t _
    rw [unscale hL]
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact le_of_not_gt (fun ht => ht.ne (congrArg F.f ((hh i).2.2 _ ht.le)))
  clear he
  induction i with
  | zero => simp
  | succ i ih =>
    rw [(hh i).2.1,pow_succ',mul_assoc,← ih,lineRate,mul_left_comm]


/-- Tie breaking by absolute step length. The search domain may be a line or a ray. -/
def NearestMove (f : E → ℝ) (g : E → E) (I : Set ℝ) (x y : E) :=
  ∃ t ∈ I, y=gd t g x ∧ ∀ h ∈ I,
    f y ≤ f (gd h g x) ∧ (f (gd h g x) ≤ f y → |t| ≤ |h|)

omit [CompleteSpace E] in
lemma nearest_move (H : NearestMove f g I x y) : LineMove f g I x y := by
  obtain ⟨t,ht,he,hf⟩ := H
  exact ⟨t,ht,he,fun h hh => (hf h hh).1⟩

omit [CompleteSpace E] in
lemma unique_nearest (hI : (0:ℝ) ∈ I)
    (H : ∀ z, LineMove f g I x z ↔ z=y) : NearestMove f g I x y := by
  obtain ⟨t,ht,he,hf⟩ := (H y).mpr rfl
  by_cases hx : g x=0
  · exact ⟨0,hI,by rw [he];simp [gd,hx],fun h hh => ⟨hf h hh,fun _ =>
      abs_zero.le.trans (abs_nonneg h)⟩⟩
  refine ⟨t,ht,he,fun h hh => ⟨hf h hh,fun hu => ?_⟩⟩
  have hv : gd h g x=gd t g x :=
    ((H _).mp ⟨h,hh,rfl,fun s hs => hu.trans (hf _ hs)⟩).trans he
  rw [gd,gd,sub_right_inj] at hv
  exact (congrArg abs (smul_left_injective ℝ hx hv)).ge

lemma to_near (H : Range L μ ν) (B : Objective f g L μ f₀) (hI : Ioi 0 ⊆ I)
    (h : NearestMove f g I x y) : Near (B.normalize H.pos) x y := by
  obtain ⟨t,ht,he,hf⟩ := h
  have hL := H.pos
  refine ⟨t*L,he.trans (congrFun (B.step_eq hL t).symm _),fun u hu => ?_⟩
  rw [show step (B.normalize hL) u=gd (u/L) g by
    rw [← B.step_eq hL,div_mul_cancel₀ _ hL.ne']]
  change L⁻¹*(f y-f₀) ≤ L⁻¹*(f (gd (u/L) g x)-f₀) ∧
    (L⁻¹*(f (gd (u/L) g x)-f₀) ≤ L⁻¹*(f y-f₀) → _)
  obtain ⟨h₁,h₂⟩ := hf _ (hI (div_pos hu hL))
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr hL),mul_le_mul_iff_right₀ (inv_pos.mpr hL),
    sub_le_sub_iff_right,sub_le_sub_iff_right,abs_mul,abs_of_pos hL]
  rw [abs_of_pos (div_pos hu hL),le_div_iff₀ hL] at h₂
  exact ⟨h₁,h₂⟩

theorem nearest_strict (H : Range L μ ν) (B : Objective f g' L μ f₀)
    (hl : Lower f g' ν) (hI : Ioi 0 ⊆ I)
    (hi : Interior (μ/L) (ν/L)) (hb : 1 < (param hi).Xi) (X : ℕ → E) (hx : f₀ < f (X 0))
    (hy : NearestMove f g' I (X 0) (X 1)) (N : ℕ) (hN : 2 ≤ N)
    (hu : ∀ i < N, LineMove f g' I (X i) (X (i+1))) :
    f (X N)-f₀ < lineRate L μ ν^N*(f (X 0)-f₀) := by
  have hp := B.normalized_pl H.pos
  have hh := normalize_lower B H.pos hl
  rw [← param_p hi] at hp
  rw [← param_lower hi] at hh
  have h0 : 0 < (B.normalize H.pos).f (X 0) := mul_pos (inv_pos.mpr H.pos) (sub_pos.mpr hx)
  have h1 (i : ℕ) (hu' : i < N) : (B.normalize H.pos).f (X (i+1)) ≤
      (B.normalize H.pos).f (step (B.normalize H.pos) (1+(param hi).d) (X i)) := by
    let t := 1+(param hi).d
    have ht : 0 < t := add_pos zero_lt_one (param hi).dpos
    have he : step (B.normalize H.pos) t = gd (t/L) g' := by
      rw [← B.step_eq H.pos,div_mul_cancel₀ _ H.pos.ne']
    obtain ⟨_,_,_,hm⟩ := hu i hu'
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hm _ (hI (div_pos ht H.pos))) f₀)
      (inv_pos.mpr H.pos).le
  have h := near_chain hb hp hh (B.normalized_nn H.pos) X h0 (to_near H B hI hy) hN h1
  rw [lineRate,optimum_interior hi]
  change L⁻¹*(f (X N)-f₀) < (param hi).Q^N*(L⁻¹*(f (X 0)-f₀)) at h
  rw [mul_left_comm _ L⁻¹] at h
  exact lt_of_mul_lt_mul_left h (inv_pos.mpr H.pos).le


#print axioms choice_sharp
#print axioms nearest_strict
end PL01.Family
