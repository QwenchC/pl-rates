import Papers.MirrorContact
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma mark_gt (B : Seed p ℓ β L) : B.z< mark B := by
  rw [mark,lt_div_iff₀ (by positivity)]
  have hw := wpos B.run.right
  rw [w] at hw
  linarith only [mul_pos B.run.hz hw]

lemma mark_lt (B : Seed p ℓ β L) : mark B<1 := by
  rw [mark,div_lt_iff₀ (by positivity)]
  linarith only [sq_pos_of_pos (sub_pos.mpr B.run.ht)]

theorem cap (D : B.Radial ∨ B.Straight) (hl : ℓ≤3/4)
    (hc : B.S B.z<c) (hu : c≤1) (hk : BackTest B c) (ht : t∈B.arcSet) :
    t*ray B c (mark B) t<1 := by
  have hr := hc.trans_le hu
  have he := mark_pos B
  let T := ray B c (mark B)
  have hd (s : ℝ) (hs : s∈B.arcSet) :
      HasDerivAt (fun x => 1-x*T x) (0-(1*T s+s*deriv T s)) s := by
    have h : HasDerivAt T (deriv T s) s :=
      (angular_deriv hs hr (positive hr hc he hs)).1.hasDerivAt
    exact (hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id' s).mul h)
  apply sub_pos.mp
  refine backward (f:=fun x => 1-x*T x) (fun s hs => (hd s hs).continuousAt) ?_ ?_ ht
  · rw [show T B.z=mark B from tip hr hc he]
    exact sub_pos.mpr ((mul_lt_of_lt_one_right B.run.hz (mark_lt B)).trans B.run.ht)
  intro s hs hx
  have h : s*T s=1 := (sub_eq_zero.mp hx).symm
  have hp : 0< s := pos_of_mul_pos_left (show 0< s*T s by rw [h];exact zero_lt_one)
    (nn hr hc (mark_gt B) hk hs).le
  have hw := wpos (B.run.inside_arc hs)
  have hn := npos B.run.lt (B.run.inside_arc hs)
  have hf := cap_factor hs h (ode hs hr hc (positive hr hc he hs))
  have hv : 0<rwgt ℓ s := div_pos hw hn
  have hh := sub_pos.mpr B.run.hu
  have ha : 0<T s+s*deriv T s := by
    apply pos_of_mul_pos_right _ (mul_pos hp hw).le
    rw [hf]
    exact add_pos_of_nonneg_of_pos (aff_c D hl hs hp hc hu) (by positivity)
  exact ⟨_,by rw [one_mul];linarith only [ha],hd s hs⟩

end PL01.Family.PG.Transfer.Seed.Mirror
