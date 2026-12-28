import Papers.BranchInverse
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def stitch (t : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  if x≤L.rβ t then f (read L.rβ t x) else g (read L.sβ t x)
def L0 (t : ℝ) := L.stitch t L.rL L.sL

variable {L}
namespace Join
variable (j : L.Join t)
include j

lemma before : L.rβ 0<L.rβ t :=
  j.radial_increasing (left_mem_Icc.mpr j.hz.le) (right_mem_Icc.mpr j.hz.le) j.hz

lemma after : L.rβ t<cut ℓ := by
  have h := j.line_decreasing (left_mem_Icc.mpr j.hz.le) (right_mem_Icc.mpr j.hz.le) j.hz
  rwa [← j.β_eq,L.line_zero] at h

lemma r_range (h : z∈Icc (0:ℝ) t) : L.rβ z∈Icc (L.rβ 0) (L.rβ t) :=
  ⟨j.radial_increasing.monotoneOn (left_mem_Icc.mpr j.hz.le) h h.1,
    j.radial_increasing.monotoneOn h (right_mem_Icc.mpr j.hz.le) h.2⟩
lemma s_range (h : z∈Icc (0:ℝ) t) : L.sβ z∈Icc (L.rβ t) (cut ℓ) := by
  rw [j.β_eq,← L.line_zero]
  exact ⟨j.line_decreasing.antitoneOn h (right_mem_Icc.mpr j.hz.le) h.2,
    j.line_decreasing.antitoneOn (left_mem_Icc.mpr j.hz.le) h h.1⟩

lemma rr : Reads L.rβ (L.rβ 0) (L.rβ t) t := by
  have h : ContinuousOn L.rβ (Icc 0 t) := fun _ e => (j.spot e).br_cont.continuousWithinAt
  exact ⟨j.radial_increasing.injOn,h,fun _ hx => intermediate_value_Icc j.hz.le h hx⟩
lemma sr : Reads L.sβ (L.rβ t) (cut ℓ) t := by
  have h : ContinuousOn L.sβ (Icc 0 t) := fun _ e => (j.spot e).bs_cont.continuousWithinAt
  rw [j.β_eq,← L.line_zero]
  exact ⟨j.line_decreasing.injOn,h,fun _ hx => intermediate_value_Icc' j.hz.le h hx⟩

omit j in
lemma left_expr (f g : ℝ → ℝ) (x : ℝ) (h : x∈Icc (L.rβ 0) (L.rβ t)) :
    L.stitch t f g x=f (read L.rβ t x) := by simp [stitch,h.2]

lemma right_expr (e : f t=g t) (x) (h : x∈Icc (L.rβ t) (cut ℓ)) :
    L.stitch t f g x=g (read L.sβ t x) := by
  rcases h.1.eq_or_lt with rfl|hh
  · simp only [stitch,le_refl,↓reduceIte]
    rw [j.rr.undo ⟨j.hz.le,le_rfl⟩,j.β_eq,j.sr.undo ⟨j.hz.le,le_rfl⟩,e]
  simp [stitch,hh.not_ge]

lemma l_eval (h : z∈Icc (0:ℝ) t) : L.stitch t f g (L.rβ z)=f z := by
  rw [left_expr f g _ (j.r_range h),j.rr.undo h]
lemma r_eval (e : f t=g t) (h : z∈Icc (0:ℝ) t) :
    L.stitch t f g (L.sβ z)=g z := by
  rw [j.right_expr e _ (j.s_range h),j.sr.undo h]

lemma continuous (e : f t=g t) (hf : ContinuousOn f (Icc 0 t))
    (hg : ContinuousOn g (Icc 0 t)) :
    ContinuousOn (L.stitch t f g) (Icc (L.rβ 0) (cut ℓ)) := by
  rw [← Icc_union_Icc_eq_Icc j.before.le j.after.le]
  exact (j.rr.curve hf (left_expr f g)).union_of_isClosed
    (j.sr.curve hg (j.right_expr e)) isClosed_Icc isClosed_Icc

lemma cL : ContinuousOn (L.L0 t) (Icc (L.rβ 0) (cut ℓ)) :=
  j.continuous j.L_eq (fun _ e => (j.spot e).lr_cont.continuousWithinAt)
    (fun _ e => (j.spot e).ls_cont.continuousWithinAt)
end Join
end Frame
end PL01.Family.PG.Transfer
