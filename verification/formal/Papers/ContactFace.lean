import Papers.CurveBody
/-! At every positive-time contact compare to earlier positions.
Only the speed bound on positions is used. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}

def offset (P : E) (w : E × ℝ) := form 1 (-P) w

lemma off_eq : offset P w=w.2-⟪P,w.1⟫ := by simp [offset,form,sub_eq_add_neg]
lemma offset_gap (P : E) (m : ℝ) (r w : E × ℝ) :
    offset P w-offset P r = energy m w-energy m r-
      ⟪P-m • r.1,w.1-r.1⟫+m/2*‖w.1-r.1‖^2 := by
  rw [off_eq,off_eq,inner_sub_left,inner_sub_right,real_inner_smul_left,
    inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm w.1 r.1]
  unfold energy;ring

lemma supporting_iff : Support S m w g ↔ ∀ r ∈ S, offset (g+m • w.1) w ≤ offset (g+m • w.1) r := by
  unfold Support
  simp only [off_eq,inner_sub_right]
  exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith

def Contact (a m T : ℝ) (X : ℝ → E) (P : E) (t : ℝ) :=
  t ∈ Icc (0:ℝ) T ∧ ∀ s ∈ Icc (0:ℝ) T, offset P (gen a m X t) ≤ offset P (gen a m X s)

def Safe (a m T : ℝ) (X : ℝ → E) :=
  ∀ P : E, 0 < m → ‖P‖ ≤ (m+√(a*(a+m)))*T →
  ∀ s t, Contact a m T X P s → Contact a m T X P t → s ≤ t →
    m*‖X t-X s‖^2 ≤ a*(t^2-s^2)

namespace Trail
variable (D : Trail a m T X)
include D

lemma knot (h : Contact a m T X P t) : a*t ≤ ‖P-m • X t‖ := by
  rcases h.1.1.eq_or_lt with rfl|hp
  · simp
  let g := P-m • X t
  have hc : Continuous (fun s : ℝ => ‖g‖+(a+1)/2*(t-s)) := by fun_prop
  have ht := (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s:=Iio t))
  have he : ∀ᶠ s in 𝓝[<] t, a*t ≤ ‖g‖+(a+1)/2*(t-s) := by
    filter_upwards [Ioo_mem_nhdsLT hp] with s hs
    have h₁ := sub_nonneg.mpr (h.2 s ⟨hs.1.le,hs.2.le.trans h.1.2⟩)
    rw [offset_gap _ m,gen_energy,gen_energy] at h₁
    change 0 ≤ a*s^2/2-a*t^2/2-⟪g,X s-X t⟫+m/2*‖X s-X t‖^2 at h₁
    have hh : ‖X s-X t‖ ≤ t-s := by
      rw [norm_sub_rev];exact D.moves _ _ hs.1.le hs.2.le h.1.2
    have hi := abs_real_inner_le_norm g (X s-X t)
    have hn := (neg_le_abs _).trans (hi.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hs.2)
    linarith only [h₁,hn,mul_le_mul_of_nonneg_right D.hm (sq_nonneg ‖X s-X t‖),
      pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg ‖X s-X t‖]
  simpa only [sub_self,mul_zero,add_zero] using ge_of_tendsto ht he

lemma single_pl (h : Contact a m T X P t) :
    2*a*energy m (gen a m X t) ≤ ‖P-m • X t‖^2 := by
  rw [gen_energy]
  linarith only [pow_le_pow_left₀ (mul_nonneg D.ha.le h.1.1) (D.knot h) 2]

end Trail

end PL01.Family.Interp.CurveHull
