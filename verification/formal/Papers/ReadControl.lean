import Papers.RaiseRead
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

def control (F : Smooth E) (h : ℝ) (x y : E) :=
  ‖F.g x‖⁻¹ • (y-(x-h • F.g x))

lemma control_spec (he : 0≤e) (hs : Step F.g h e x y) :
    ‖control F h x y‖ ≤ |h| *e ∧ y=x-h • F.g x+‖F.g x‖ • control F h x y := by
  by_cases hg : ‖F.g x‖=0
  · rw [Step,hg,mul_zero,norm_le_zero_iff,sub_eq_zero] at hs
    rw [control,hg,inv_zero,zero_smul,zero_smul,add_zero,norm_zero]
    exact ⟨mul_nonneg (abs_nonneg _) he,hs⟩
  have hp := (norm_nonneg _).lt_of_ne (Ne.symm hg)
  rw [control,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm ‖F.g x‖,smul_inv_smul₀ hg,add_sub_cancel]
  exact ⟨hs,rfl⟩

def follow (F G : Smooth E) (V : ℕ → E) (h : ℝ) : ℕ → E
  | 0 => V 0
  | i+1 =>
    let x := follow F G V h i
    x-h • G.g x+‖G.g x‖ • control F h (V i) (V (i+1))

lemma bound (V : ℕ → E) (he : 0≤e) (hs : ∀ i<N,Step F.g h e (V i) (V (i+1)))
    (G : Smooth E) (i : ℕ) (hi : i<N) :
    Step G.g h e (follow F G V h i) (follow F G V h (i+1)) := by
  rw [Step,follow]
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (control_spec he (hs i hi)).1 (norm_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma follow_lim (V : ℕ → E) (he : 0≤e) (hs : ∀ i<N,Step F.g h e (V i) (V (i+1))) :
    Tendsto (fun s => follow F (Gauss.normalized F s) V h N) (𝓝[>] 0) (𝓝 (V N)) := by
  induction N with
  | zero => exact tendsto_const_nhds
  | succ i ih =>
    have ht := ih (fun j hj => hs j (Nat.lt_succ_of_lt hj))
    have hg := Gauss.g_lim F ht
    have hk := (ht.sub (hg.const_smul h)).add
      (hg.norm.smul_const (control F h (V i) (V (i+1))))
    rw [← (control_spec he (hs i (Nat.lt_succ_self i))).2] at hk
    exact hk

theorem smooth_read (M : Basin F q o) (hl : Strong F ℓ) (hp : 0<p) (hq : p<q)
    (V : ℕ → E) (he : 0≤e) (hs : ∀ i<N,Step F.g h e (V i) (V (i+1)))
    (hx : 0<F.f (V 0)) (hc : c*F.f (V 0)<F.f (V N)) :
    ∃ (G : Smooth E) (W : ℕ → E), Gauss.Good G p ℓ ∧
      0<G.f (W 0) ∧ (∀ i<N,Step G.g h e (W i) (W (i+1))) ∧ c*G.f (W 0)<G.f (W N) := by
  have h0 := Gauss.f_lim (x:=V 0) M hl (u:=fun _ => V 0) tendsto_const_nhds
  have h1 := Gauss.f_lim M hl (follow_lim V he hs)
  obtain ⟨s,hg,hx',hc'⟩ := ((Gauss.preservation M hl hp hq).and
    ((h0.eventually (lt_mem_nhds hx)).and ((h0.const_mul c).eventually_lt h1 hc))).exists
  exact ⟨_,follow F (Gauss.normalized F s) V h,hg.1,hx',bound V he hs _,hc'⟩

end Relative.Return
end PL01.Family
