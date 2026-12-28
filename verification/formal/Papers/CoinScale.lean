import Papers.Master
/-! Paper III §8. A uniform scalar closing argument with λ=t, ζ=t². -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual.Coin
variable {u C D k m n L y t : ℝ}


lemma absorb (hC : 0<C) (ht : 0<t) (hsmall : 2*C*t^2 ≤ 1/4) (hL : 0≤L)
    (hc : n^2 ≤ 2*t^2*m) (hs : m ≤ C*(L+t^2*m+n*(√L+t^2))) :
    m ≤ 3*C*L + 4*C^2*t^6 := by
  have hm : 0 ≤ m := nonneg_of_mul_nonneg_right ((sq_nonneg n).trans hc) (by positivity)
  have h1 : C*n*t^2 ≤ m/4+2*C^2*t^6 := by
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    linarith only [sq_nonneg (n-4*C*t^4),hc]
  have h2 := sq_nonneg (n-√L)
  rw [sub_sq,Real.sq_sqrt hL] at h2
  linarith only [hs,h1,mul_le_mul_of_nonneg_left h2 hC.le,mul_le_mul_of_nonneg_left hc hC.le,
    mul_le_mul_of_nonneg_right hsmall hm]

def small (C D u k t : ℝ) : Prop :=
  0<t ∧ t<1 ∧ 2*C*t^2 ≤ 1/4 ∧ 3*u*C*t^2+D*t^3 ≤ 1/2 ∧
    4*u*C^2*t^3+D*t^2+((8*C^2+(24*C*D)^2)/(48*C)+2*D^2)*t ≤ k/2

theorem choose (C D u : ℝ) (hk : 0<k) : ∃ t, small C D u k t := by
  have h₁ : Continuous (fun t : ℝ => 2*C*t^2) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => 3*u*C*t^2+D*t^3) := by fun_prop
  have h₃ : Continuous
      (fun t : ℝ => 4*u*C^2*t^3+D*t^2+((8*C^2+(24*C*D)^2)/(48*C)+2*D^2)*t) := by fun_prop
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, small C D u k t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (h₁.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually
        (gt_mem_nhds (show 2*C*(0:ℝ)^2 < 1/4 by norm_num)),
      (h₂.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually
        (gt_mem_nhds (show 3*u*C*0^2+D*0^3 < 1/2 by norm_num)),
      (h₃.continuousWithinAt (s:=Ioi 0) (x:=0)).eventually (gt_mem_nhds (show
        4*u*C^2*0^3+D*0^2+((8*C^2+(24*C*D)^2)/(48*C)+2*D^2)*0 < k/2 by simpa using hk))]
      with t ht h1 h2 h3
    exact ⟨ht.1,ht.2,h1.le,h2.le,h3.le⟩
  exact e.exists

theorem pay (hC : 0<C) (hu : 0≤u) (ht : small C D u k t)
    (hL : 0≤L) (hc : n^2 ≤ 2*t^2*m) (hs : m ≤ C*(L+t^2*m+n*(√L+t^2)))
    (hy : k*t^2-D*(L+n+√L+t^4) ≤ y) :
    t^2*(u*m-t*y)-L ≤ -(k/2)*t^5 := by
  obtain ⟨hp,hq,h1,h2,h3⟩ := ht
  have hm := absorb hC hp h1 hL hc hs
  have hn : n^2 ≤ 6*C*L + 8*C^2*t^6 := by
    have hm' : 0 ≤ m := nonneg_of_mul_nonneg_right ((sq_nonneg n).trans hc) (by positivity)
    have hl := pow_le_one₀ hp.le hq.le (n:=2)
    linarith only [hc,hm,mul_le_mul_of_nonneg_right hl hm']
  have hn' : D*t^3*n ≤ L/8 + (8*C^2+(24*C*D)^2)/(48*C)*t^6 := by
    have he : 48*C*((8*C^2+(24*C*D)^2)/(48*C)) = 8*C^2+(24*C*D)^2 := by field_simp
    apply le_of_mul_le_mul_left _ (show 0 < 48*C by positivity)
    linarith only [hn,sq_nonneg (n-24*C*D*t^3),congrArg (fun x : ℝ => x*t^6) he]
  have hl : D*t^3*√L ≤ L/8+2*D^2*t^6 := by
    have h := sq_nonneg (√L - 4*D*t^3)
    rw [sub_sq,Real.sq_sqrt hL] at h
    linarith only [h]
  linarith only [hL,hn',hl,mul_le_mul_of_nonneg_left hy (pow_nonneg hp.le 3),
    mul_le_mul_of_nonneg_left hm (show 0≤u*t^2 by positivity),
    mul_le_mul_of_nonneg_right h2 hL,mul_le_mul_of_nonneg_right h3 (pow_nonneg hp.le 5)]

end PL01.Family.TwoQuery.Dual.Coin
