import Papers.ShaleNarrow
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

lemma full_norm (J : Base →ₗᵢ[ℝ] E) (F : Smooth Base) (x : E) :
    ‖F.g (project J x)‖≤‖(extend J F).g x‖ ∧ ‖rest J x‖≤‖(extend J F).g x‖ := by
  have hn := norm_add_sq_real (J (F.g (project J x))) (rest J x)
  rw [ortho,J.norm_map,←Lift.gradient] at hn
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    linarith only [hn,sq_nonneg ‖F.g (project J x)‖,sq_nonneg ‖rest J x‖]

lemma lifted_read {u B : Base} (he : 0≤ε) (hn : 0≤ν)
    (ha : ε+(2+ε)*8*ν≤δ) (hu : ‖B-(u-F.g u)‖≤ε*‖F.g u‖)
    (h : ‖project J x-u‖≤8*ν*‖rest J x‖) :
    ‖(x-J B)-(extend J F).g x‖≤δ*‖(extend J F).g x‖ := by
  have hd := (full_norm J F x)
  have hx := h.trans (mul_le_mul_of_nonneg_left hd.2 (by positivity))
  have hg := (F.lip (project J x) u).trans hx
  have e : (x-J B)-(extend J F).g x=J (project J x-F.g (project J x)-B) := by
    rw [Lift.gradient,rest,map_sub,map_sub];abel
  have hb := norm_sub_le (project J x-u) (F.g (project J x)-F.g u)
  rw [sub_sub_sub_comm] at hb
  have hf := norm_le_norm_sub_add (F.g u) (F.g (project J x))
  rw [norm_sub_rev] at hf
  rw [e,J.norm_map]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u-F.g u) _).trans ?_
  rw [norm_sub_rev _ B]
  linarith only [hb,hx,hg,hu,mul_le_mul_of_nonneg_left (hf.trans (add_le_add hg hd.1)) he,
    mul_le_mul_of_nonneg_right ha (norm_nonneg ((extend J F).g x))]

lemma head_read (G : Guard F A p ε r) (he : 0≤ε) (hn : 0≤ν) (hu : ν≤1/8)
    (ha : ε+(2+ε)*8*ν≤δ) (hx : narrow J ν x) :
    ‖x-J A-(extend J F).g x‖≤δ*‖(extend J F).g x‖ := by
  apply lifted_read (u:=0) he hn ha
  · simpa only [zero_sub,sub_neg_eq_add] using G.first
  rw [sub_zero]
  exact (thin_rest hx hn (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma value_low (G : Guard F A p ε r) (hp : protects F A B r)
    (hx : narrow J ν x) (hy : narrow J ν ((lock (J A) x).starProjection y))
    (hn : 0≤ν) (hu : ν≤1/8) (hz : z∈(after (lock (J A) x) y (J B))ᗮ) :
    r-48*ν≤(extend J F).f z := by
  obtain ⟨w,hw,h⟩ := exposed hx hy hn hu hz
  have hr : r≤1 := by simpa only [G.unit] using hp _ (Submodule.zero_mem _)
  rcases le_total 1 ((extend J F).f z) with hl|hl
  · linarith only [hr,hl,hn]
  rw [Lift.value] at hl ⊢
  have h₀ := G.law.nn (project J z)
  have h₁ : ‖rest J z‖≤2 := by nlinarith only [h₀,hl]
  have h₂ : ‖F.g (project J z)‖≤2 := by
    nlinarith only [hl,F.descent G.law.nn (project J z),sq_nonneg ‖rest J z‖]
  rw [norm_sub_rev] at h
  have hs := h.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hm : ‖w-project J z‖≤2 := by linarith only [hs,hu]
  have ht := (abs_le.mp (F.quadratic (project J z) (w-project J z))).2
  rw [add_sub_cancel] at ht
  linarith only [ht,hp _ hw,hs,mul_le_mul_of_nonneg_right hm (norm_nonneg (w-project J z)),
    (real_inner_le_norm (F.g (project J z)) (w-project J z)).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg (w-project J z))),sq_nonneg ‖rest J z‖]

end PL01.Family.Coin.Noise.OracleGame.Hidden
