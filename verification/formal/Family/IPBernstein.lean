import Family.IPMesh
/-! Finite inner certificates from Bernstein coefficients on chords. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}
variable {t : ℝ} {N : ℕ} {q : ℕ → ℝ} {Y : ι → ℕ → E}

def line (x y : E) (t : ℝ) := x+t • (y-x)

omit [CompleteSpace E] in
lemma line_zero (x y : E) : line x y 0 = x := by simp [line]

omit [CompleteSpace E] in
lemma line_one (x y : E) : line x y 1 = y := by simp only [line,one_smul];abel

omit [CompleteSpace E] in
lemma Site.test_line (s : Site E) (m : ℝ) (x y : E) (t : ℝ) :
    s.test m (line x y t) = (1-t)*s.test m x + t*s.test m y +
      m/2*t*(1-t)*‖y-x‖^2 := by
  have he : line x y t-s.y = (1-t) • (x-s.y)+t • (y-s.y) := by
    unfold line
    module
  have h1 : y-x=(y-s.y)-(x-s.y) := by abel
  unfold Site.test
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,h1,norm_sub_sq_real (y-s.y) (x-s.y),
    real_inner_comm (y-s.y) (x-s.y)]
  ring

/-- No auxiliary polynomial nonnegativity problem for the lower bound. -/
def Middle (m e : ℝ) (s : Site E) (u v : ℝ) (x y : E) :=
  (u^2*e-s.test m x)+(v^2*e-s.test m y) ≥
    (u-v)^2*e+m/2*‖y-x‖^2

omit [CompleteSpace E] in
lemma bernstein {x y : E} {s : Site E} {e u v : ℝ}
    (h1 : s.test m x ≤ u^2*e) (h2 : s.test m y ≤ v^2*e)
    (h3 : Middle m e s u v x y) (ht : t ∈ Icc (0:ℝ) 1) :
    s.test m (line x y t) ≤ ((1-t)*u+t*v)^2*e := by
  rw [Site.test_line]
  unfold Middle at h3
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

structure InnerGrid (a m : ℝ) (d : ι → Site E) (N : ℕ) (q : ℕ → ℝ) (Y : ι → ℕ → E) : Prop
    extends Grid a m d N q Y where
  mid : ∀ i, ∀ j < N, ∀ l,
    Middle m (d i).rest (d l) (q j) (q (j+1)) (Y i j) (Y i (j+1))

/-- A continuous piece of a path, oriented from higher to lower parameter. -/
def Piece (a m : ℝ) (d : ι → Site E) (i : ι) (u v : ℝ) (x y : E) :=
  ∃ f : ℝ → E, f u = x ∧ f v = y ∧
    (∀ s t : ℝ, v ≤ s → s ≤ t → t ≤ u →
      ‖f s-f t‖ ≤ (t-s)*(d i).radius a) ∧
    ∀ t ∈ Icc v u, ∀ j, (d j).test m (f t) ≤ t^2*(d i).rest

omit [CompleteSpace E] in
lemma chord {x y : E} {i : ι} {u v : ℝ}
    (h : 0 < u-v)
    (hl : ‖y-x‖ ≤ (u-v)*(d i).radius a)
    (h1 : ∀ j, (d j).test m x ≤ u^2*(d i).rest)
    (h2 : ∀ j, (d j).test m y ≤ v^2*(d i).rest)
    (h3 : ∀ j, Middle m (d i).rest (d j) u v x y) :
    Piece a m d i u v x y := by
  let b (s : ℝ) := (u-s)/(u-v)
  have h0 : b u=0 := by simp [b]
  have he : b v=1 := div_self h.ne'
  refine ⟨fun s => line x y (b s),by simp only [h0,line_zero],by simp only [he,line_one],?_,?_⟩
  · intro s t _ hst _
    have hd : line x y (b s)-line x y (b t) = ((t-s)/(u-v)) • (y-x) := by
      rw [show (t-s)/(u-v)=b s-b t by unfold b;ring]
      unfold line
      module
    rw [hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) h.le)]
    have h4 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hst)
    field_simp
    linarith only [h4]
  · intro s hs j
    have hb : b s ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs.2) h.le,(div_le_iff₀ h).mpr (by linarith only [hs.1])⟩
    have h4 := bernstein (h1 j) (h2 j) (h3 j) hb
    rwa [show (1-b s)*u+b s*v=s by unfold b;field_simp;ring] at h4

omit [CompleteSpace E] in
lemma Piece.join {x y z : E} {i : ι} {u v w : ℝ} (h : w ≤ v) (h' : v ≤ u)
    (H : Piece a m d i u v x y) (J : Piece a m d i v w y z) :
    Piece a m d i u w x z := by
  obtain ⟨f,hf,hf',lf,tf⟩ := H
  obtain ⟨g,hg,hg',lg,tg⟩ := J
  have he := hf'.trans hg.symm
  let k (s : ℝ) := if v ≤ s then f s else g s
  have kh {s : ℝ} (hs : v ≤ s) : k s=f s := by simp [k,hs]
  have kl {s : ℝ} (hs : s ≤ v) : k s=g s := by
    rcases hs.eq_or_lt with hs | hs
    · rw [hs,kh le_rfl,he]
    simp [k,not_le.mpr hs]
  refine ⟨k,(kh h').trans hf,(kl h).trans hg',?_,?_⟩
  · intro s t hw hs hu
    rcases le_total v s with h1 | h1
    · rw [kh h1,kh (h1.trans hs)]
      exact lf s t h1 hs hu
    rcases le_total t v with h2 | h2
    · rw [kl (hs.trans h2),kl h2]
      exact lg s t hw hs h2
    rw [kl h1,kh h2]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (g v) _).trans
    have h3 := lf v t le_rfl h2 hu
    rw [he] at h3
    linarith only [h3,lg s v hw h1 le_rfl]
  · intro s hs j
    rcases le_total v s with h1 | h1
    · rw [kh h1]
      exact tf s ⟨h1,hs.2⟩ j
    rw [kl h1]
    exact tg s ⟨hs.1,h1⟩ j

omit [CompleteSpace E] in
lemma InnerGrid.piece (p : Partition t N q) (H : InnerGrid a m d N q Y) (i : ι)
    (j : ℕ) (hj : j ≤ N) : Piece a m d i 1 (q j) (Y i 0) (Y i j) := by
  induction j with
  | zero =>
    have h := H.test i 0 hj
    rw [p.start] at h ⊢
    refine ⟨fun _ => Y i 0,rfl,rfl,?_,?_⟩
    · intro u v _ huv _
      rw [sub_self,norm_zero]
      exact mul_nonneg (sub_nonneg.mpr huv) ((d i).radius_nn _)
    · intro t ht l
      rw [ht.2.antisymm ht.1]
      exact h l
  | succ j ih =>
    have hh := Nat.le_of_succ_le hj
    have h := ih hh
    have hg := (p.delta j hj).1
    rcases hg.eq_or_lt with hz | hp
    · have he := sub_eq_zero.mp hz.symm
      have hl := H.segment i j hj
      rw [← hz,zero_mul] at hl
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp hl),← he]
      exact h
    exact h.join (sub_nonneg.mp hg) (p.inside j hh).2
      (chord hp (H.segment i j hj) (H.test i j hh) (H.test i _ hj) (H.mid i j hj))

omit [CompleteSpace E] in
theorem InnerGrid.walks (p : Partition t N q) (H : InnerGrid a m d N q Y) :
    ∃ X, Walks a m d X := by
  have h (i : ι) := H.piece p i N le_rfl
  simp only [p.stop,Piece] at h
  choose X hx hy hl ht using h
  refine ⟨X,H.nn,fun i => (hx i).trans (H.tip i),?_,ht,?_⟩
  · intro i u hu v hv
    rcases le_total u v with h1 | h1
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)]
      exact hl i u v hu.1 h1 hv.2
    rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr h1)]
    exact hl i v u hv.1 h1 hu.2
  · intro hm i j
    rw [hy,hy,H.common hm]

/-- A single feasible inner grid certifies true global interpolation. -/
theorem InnerGrid.sufficient [Nonempty ι] (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (p : Partition t N q) (H : InnerGrid a m d N q Y) :
    ∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d) :=
  (walks_iff ha hm hs d).mpr (H.walks p)
