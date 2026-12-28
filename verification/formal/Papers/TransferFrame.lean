import Papers.TransferPair
/-! A fundamental frame with midpoint data and a unit Wronskian. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

lemma inside (ha : |a|<1) (hb : |b|<1) (ht : t∈Icc a b) : |t|<1 :=
  abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le ht.1,ht.2.trans_lt (abs_lt.mp hb).2⟩

lemma flat (hd : ∀ t : ℝ, |t|<1 → HasDerivAt f 0 t) (ha : |a|<1) (hb : |b|<1) :
    f a=f b := by
  have hh {x y : ℝ} (hx : |x|<1) (hy : |y|<1) (he : x<y) : f x=f y := by
    obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) he
      (fun _ ht => (hd _ (inside hx hy ht)).continuousAt.continuousWithinAt)
      (fun _ ht => hd _ (inside hx hy (Ioo_subset_Icc_self ht)))
    linarith only [(eq_div_iff (sub_ne_zero.mpr he.ne')).mp hu]
  rcases lt_trichotomy a b with e|e|e
  · exact hh ha hb e
  · rw [e]
  exact (hh hb ha e).symm

namespace Run
lemma wronski (U : Run p ℓ X Y) (T : Run p ℓ f g) (ha : |a|<1) (hb : |b|<1) :
    X a*g a-Y a*f a=X b*g b-Y b*f b := by
  apply flat (f:=fun t => X t*g t-Y t*f t) _ ha hb
  intro t ht
  convert! (((U.dx t ht).mul (T.dy t ht)).sub ((U.dy t ht).mul (T.dx t ht))) using 1
  ring

lemma reflect (U : Run p ℓ X Y) : Run p ℓ (fun t => X (-t)) (fun t => -Y (-t)) := by
  constructor <;> intro t ht
  · simpa [Function.comp_def,B,W,V,w,n] using (U.dx (-t) (by simpa using ht)).comp t (hasDerivAt_neg t)
  simpa [Function.comp_def,C,W,V,w,n] using! ((U.dy (-t) (by simpa using ht)).comp t (hasDerivAt_neg t)).neg

lemma scale (U : Run p ℓ X Y) (r : ℝ) : Run p ℓ (fun t => r*X t) (fun t => r*Y t) := by
  constructor <;> intro t ht
  · convert! (U.dx t ht).const_mul r using 1;ring
  convert! (U.dy t ht).const_mul r using 1;ring

lemma plus (U : Run p ℓ X Y) (T : Run p ℓ f g) : Run p ℓ (fun t => X t+f t) (fun t => Y t+g t) := by
  constructor <;> intro t ht
  · rw [mul_add];exact (U.dx t ht).add (T.dx t ht)
  rw [mul_add];exact (U.dy t ht).add (T.dy t ht)
end Run

structure Frame (p ℓ : ℝ) extends Domain p ℓ where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  D : ℝ → ℝ
  fst : Run p ℓ A C
  snd : Run p ℓ B D
  a0 : A 0=1
  c0 : C 0=0
  b0 : B 0=0
  d0 : D 0=1

lemma Domain.start (h : Domain p ℓ) : Nonempty (Frame p ℓ) := by
  obtain ⟨A,C,h1,h2,hf⟩ := solution p h.lt 1 0
  obtain ⟨B,D,h3,h4,hg⟩ := solution p h.lt 0 1
  exact ⟨⟨h,A,B,C,D,hf,hg,h1,h2,h3,h4⟩⟩

lemma az : |(0:ℝ)|<1 := by norm_num

namespace Frame
variable (L : Frame p ℓ)

lemma det (ht : |t|<1) : L.A t * L.D t-L.C t*L.B t=1 := by
  simpa [L.a0,L.b0,L.c0,L.d0] using L.fst.wronski L.snd ht az

include L in
lemma formula (U : Run p ℓ X Y) (ht : |t|<1) :
    X t=L.A t*X 0+L.B t*Y 0 ∧ Y t=L.C t*X 0+L.D t*Y 0 := by
  have h := U.wronski L.snd ht az
  have g := L.fst.wronski U ht az
  rw [L.d0,L.b0] at h
  rw [L.a0,L.c0] at g
  constructor
  · linear_combination L.A t*h + L.B t*g - X t*L.det ht
  linear_combination L.C t*h + L.D t*g - Y t*L.det ht

lemma symmetry (ht : |t|<1) :
    L.A (-t)=L.A t ∧ L.B (-t)= -L.B t ∧ L.C (-t)= -L.C t ∧ L.D (-t)=L.D t := by
  have h := L.formula L.fst.reflect ht
  have g := L.formula L.snd.reflect ht
  simp only [neg_zero,L.a0,L.b0,L.c0,L.d0] at h g
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
end Frame
end PL01.Family.PG.Transfer
