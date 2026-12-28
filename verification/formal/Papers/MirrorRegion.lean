import Papers.MirrorCap
import Papers.TileCover
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

open Forms

lemma best_travel (U : Orbit p ℓ t X Y) (hs : X (-t)=0) (hf : Y (-t)=1) :
    2*t*avg (gamma ℓ t) (ℓ*t^2)≤R ℓ t*X t := by
  have h0 : P ℓ X Y (-t)=1 := by simp [P,hs,hf]
  have ht := U.hz
  have hh : t≤ t := le_rfl
  let f := prim (gamma ℓ t) (ℓ*t^2)
  let a := fun y => 1-(1-gamma ℓ t)*Forms.ker (ℓ*t^2) y
  have hi (y : ℝ) (h : y∈Icc (-1:ℝ) 1) : t*y∈Icc (-t) t := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le (abs_le.mpr h)).trans hh
  have h : f 1*(1:ℝ)*t-f (-1)*(1:ℝ)*t ≤
      R ℓ (t*1)*X (t*1)-R ℓ (t*(-1))*X (t*(-1)) := by
    refine compare_derivs (f:=fun y => f y*(1:ℝ)*t)
      (g:=fun y => R ℓ (t*y)*X (t*y)) (f':=fun y => a y*(1:ℝ)*t)
      (g':=fun y => gamma ℓ (t*y)*P ℓ X Y (t*y)*t)
      (by norm_num : (-1:ℝ)≤1) (fun y _ => ?_) (fun y e => ?_) ?_
    · exact ((prim_deriv _ _ _).mul_const _).mul_const _
    · have hd : HasDerivAt (fun y => t*y) t y := by
        simpa using (hasDerivAt_id' y).const_mul t
      exact (U.rsd (U.inside_arc (hi _ e))).comp y hd
    intro y hy
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (ker_bound U.lt ht (hh.trans_lt U.ht) (abs_le.mpr hy))
      (h0 ▸ U.end_P (hi _ hy)) zero_le_one
      (gp U.lt (U.inside_arc (hi _ hy))).le) ht.le
  simp only [mul_one,mul_neg_one,R_even,← sub_mul] at h
  unfold f at h
  rw [prim_ends] at h
  rw [hs] at h
  linarith only [h]

theorem available {M : Frame p ℓ} (D : M.Spot z) (hz : 0<z) :
    2*z^2*(1-ℓ)*avg (gamma ℓ z) (ℓ*z^2)≤(1+z^2)*R ℓ z := by
  obtain ⟨S,F,U,hs,hf,he,_⟩ := M.arc hz D.hu le_rfl zero_le_one (by norm_num)
  have h := best_travel U hs hf
  rw [he,M.top_eq] at h
  have hd := sub_pos.mpr M.lt
  have hr := Rp M.lt D.abs
  linear_combination z*(1-ℓ)*h+R ℓ z*D.mass

lemma denied (h : Tile.Gate q ℓ) (hq : 0<q) (hl : ℓ<1)
    (hn : 0<1-ℓ*q) (he : g^2*(1-ℓ*q)=1-q) :
    (1+q)*(g*(1-ℓ*q))<2*q*(1-ℓ)*avg g (ℓ*q) := by
  by_contra! hh
  have hp : 0<Tile.lead q ℓ := by
    have h1 : 0<315-Tile.shape (ℓ*q) := by linarith only [h.coef]
    exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hl)) h1
  have ha : Tile.lead q ℓ≤g*Tile.trail q ℓ := by
    unfold Tile.lead Tile.trail Tile.shape
    unfold avg at hh
    linear_combination 315*hh
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2) hn.le
  have hq' := h.bound
  unfold Tile.obstruct at hq'
  rw [mul_pow,mul_right_comm (g^2),he] at hb
  linarith only [hb,hq']

theorem region {M : Frame p ℓ} (D : M.Spot z) (hz : 0<z) (hl : ℓ≤3/4) :
    z^2<Tile.quota ℓ (max ℓ 0) := by
  by_contra! h
  have hh := available D hz
  rw [← Cutoff.gs M.lt D.abs,n] at hh
  have hu := gn M.lt D.abs
  rw [n,w] at hu
  exact (denied (Tile.far M.hl hl h D.qlt.le) (sq_pos_of_pos hz)
    M.lt (npos M.lt D.abs) hu).not_ge hh

end PL01.Family.PG.Transfer.Seed.Mirror
