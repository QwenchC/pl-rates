import Family.IPCross
/-! Paper III, interpolation lemma, in exactly the radius and time convention
of the two-query argument. In particular no positive-energy assumption is
made at an observation. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace TwoQuery
open Interp
variable {ι : Type*} {a : ℝ} {d : ι → Site E}

def rad (a : ℝ) (s : Site E) := √(2*a*s.rest)

structure Paths (a : ℝ) (d : ι → Site E) (X : ι → ℝ → E) : Prop where
  nn : ∀ i, 0 ≤ (d i).rest
  tip : ∀ i, X i (rad a (d i)) = (d i).y
  speed : ∀ i, ∀ u ∈ Icc 0 (rad a (d i)), ∀ v ∈ Icc 0 (rad a (d i)),
    ‖X i u-X i v‖ ≤ |u-v|/a
  cap : ∀ i, ∀ u ∈ Icc 0 (rad a (d i)), ∀ j,
    (d j).rest + ⟪(d j).g, X i u - (d j).y⟫ ≤ u^2 / (2*a)

section
omit [CompleteSpace E]
omit [InnerProductSpace ℝ E] in
lemma radius_scale (ha : 0 < a) {s : Site E} (hs : 0 ≤ s.rest) :
    rad a s = a * s.radius a := by
  have h := s.radius_nn a
  have : (rad a s)^2 = (a*s.radius a)^2 := by
    rw [rad,sq_sqrt (by positivity),mul_pow]
    linear_combination -2*a * (Site.height ha hs)
  exact (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg ha.le h)).mp this

lemma scaled (ha : 0 < a) {X : ι → ℝ → E} (P : Paths a d X) :
    Walks a 0 d (fun i t => X i (t*rad a (d i))) := by
  have ft (i : ι) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
      t*rad a (d i) ∈ Icc 0 (rad a (d i)) :=
    ⟨mul_nonneg h.1 (sqrt_nonneg _),mul_le_of_le_one_left (sqrt_nonneg _) h.2⟩
  refine ⟨P.nn,fun i => by rw [one_mul,P.tip],?_,?_,fun h => (lt_irrefl _ h).elim⟩
  · intro i t ht u hu
    apply (P.speed i _ (ft i ht) _ (ft i hu)).trans
    rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ rad a (d i) from sqrt_nonneg _),
      radius_scale ha (P.nn i)]
    exact le_of_eq (by field_simp)
  intro i t ht j
  simp only [Site.test,zero_div,zero_mul,sub_zero]
  apply (P.cap i _ (ft i ht) j).trans
  have hd := P.nn i
  rw [mul_pow,rad,sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp)

lemma unscaled (ha : 0 < a) {X : ι → ℝ → E} (P : Walks a 0 d X) :
    ∃ Y, Paths a d Y := by
  let t (i : ι) (u : ℝ) := if rad a (d i) = 0 then (1:ℝ) else u/rad a (d i)
  have rt (i : ι) : 0 ≤ rad a (d i) := sqrt_nonneg _
  have ft (i : ι) {u : ℝ} (hu : u ∈ Icc 0 (rad a (d i))) :
      t i u ∈ Icc (0:ℝ) 1 ∧ t i u*rad a (d i) = u := by
    unfold t
    split_ifs with h
    · rw [h] at hu ⊢
      exact ⟨⟨zero_le_one,le_rfl⟩,by linarith [hu.1,hu.2]⟩
    have hp := (rt i).lt_of_ne (Ne.symm h)
    exact ⟨⟨div_nonneg hu.1 hp.le,(div_le_one hp).mpr hu.2⟩,div_mul_cancel₀ _ h⟩
  refine ⟨fun i u => X i (t i u),P.nn,?_,?_,?_⟩
  · intro i
    have ht : t i (rad a (d i)) = 1 := by
      unfold t
      split_ifs with h
      · rfl
      exact div_self h
    rw [ht,P.tip]
  · intro i u hu v hv
    apply (P.travel i _ (ft i hu).1 _ (ft i hv).1).trans
    rw [le_div_iff₀ ha, mul_assoc, mul_comm _ a, ← radius_scale ha (P.nn i),
      ← abs_of_nonneg (rt i), ← abs_mul, sub_mul,(ft i hu).2,(ft i hv).2]
  intro i u hu j
  have h := P.test i _ (ft i hu).1 j
  simp only [Site.test,zero_div,zero_mul,sub_zero] at h
  apply h.trans
  have hd := P.nn i
  have he := congrArg (fun x : ℝ => x^2) (ft i hu).2
  rw [mul_pow,rad,sq_sqrt (by positivity)] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

end

theorem extension [Nonempty ι] (ha : 0 < a) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) 0 (range d)) ↔ ∃ X, Paths a d X := by
  have h := walks_iff ha (m:=0) le_rfl (by positivity) d
  norm_num at h
  rw [h]
  exact ⟨fun ⟨_,hw⟩ => unscaled ha hw,fun ⟨_,hp⟩ => ⟨_,scaled ha hp⟩⟩

theorem interpolation [Nonempty ι] {p : ℝ} (hp : 0 < p) (hp' : p < 1) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F p 0 (range d)) ↔ ∃ X, Paths (p/(1-p)) d X := by
  have h : 0 < 1-p := by linarith
  have he := extension (div_pos hp h) d
  rw [show p/(1-p)/(1+p/(1-p))=p by field_simp;ring] at he
  exact he
end TwoQuery
end PL01.Family
