import Papers.GroveSqrt
import Papers.GroveAnchor
import Papers.SlateFields
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Complex
structure Frame (A : Grid) where
  z : ℂ
  u : ℂ
  t : ℂ
  real : Prop
  dom : Context A z u

/-- Validity along a holomorphic curve and consistency on the real slice. -/
def Link (L : Frame A) (X : Box) (M : ℂ → ℂ) (x : ℝ) :=
  X.ok=true → Fits A L.z L.u X (M L.t) ∧
    DifferentiableAt ℂ M L.t ∧ (L.real → M L.t=(x:ℂ))

variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}
lemma Link.correct (H : Link L₀ X M f₀) : Safe A L₀.z L₀.u X (M L₀.t) :=
  fun h => (H h).1
lemma Link.add (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (add A X Y) (fun t => M t+N t) (f₀+g₀) := by
  intro he
  have h := he
  simp only [Plane.add,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.2
  exact ⟨H.correct.add L₀.dom H'.correct he,d.add d',fun f => by simp only [r f,r' f,ofReal_add]⟩
lemma Link.sub (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (sub A X Y) (fun t => M t-N t) (f₀-g₀) := by
  intro he
  have h := he
  simp only [Plane.sub,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.2
  exact ⟨H.correct.sub L₀.dom H'.correct he,d.sub d',fun f => by simp only [r f,r' f,ofReal_sub]⟩
lemma Link.mul (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (mul A X Y) (fun t => M t*N t) (f₀*g₀) := by
  intro he
  have h := he
  simp only [Plane.mul,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.2
  exact ⟨H.correct.mul L₀.dom H'.correct he,d.mul d',fun f => by simp only [r f,r' f,ofReal_mul]⟩
lemma Frame.nat (L : Frame A) (i : ℕ) : Link L (nat A i) (fun _ => (i:ℂ)) (i:ℝ) :=
  fun h => ⟨L.dom.toRoom.nat i h,differentiableAt_const _,fun _ => by simp⟩
lemma Frame.rat (L : Frame A) (i j : ℕ) :
    Link L (rat A i j) (fun _ => (i:ℂ)/j) ((i:ℝ)/j) :=
  fun h => ⟨L.dom.toRoom.rat i j h,differentiableAt_const _,fun _ => by simp⟩


lemma Link.quot (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) (V : Safe A L₀.z L₀.u Z β) :
    Link L₀ (quot A X Y Z) (fun t => M t/N t) (f₀/g₀) := by
  intro he
  have h := he
  simp only [Plane.quot,Plane.inflate,Plane.sub,Plane.mul,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,⟨⟨hx,⟨⟨hy,_⟩,_⟩⟩,_⟩⟩,hl⟩ := h
  obtain ⟨_,d,r⟩ := H hx
  obtain ⟨e,d',r'⟩ := H' hy
  exact ⟨H.correct.quot L₀.dom H'.correct V he,
    d.div d' (e.ne_zero L₀.dom hl),fun f => by simp only [r f,r' f,ofReal_div]⟩

lemma positive_sqrt_real {a : ℝ} (ha : 0<a) : Complex.sqrt (a:ℂ)=(Real.sqrt a:ℂ) := by
  open ComplexOrder in
    simpa using Complex.sqrt_of_nonneg (show (0:ℂ)≤a from (RCLike.ofReal_nonneg (K:=ℂ)).mpr ha.le)

lemma Link.root (H : Link L₀ X M f₀) (V : Safe A L₀.z L₀.u Y β) :
    Link L₀ (root A X Y) (fun t => Complex.sqrt (M t)) (Real.sqrt f₀) := by
  intro he
  have h := he
  simp only [Plane.root,Plane.inflate,Plane.sub,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx : X.ok=true := h.1.1.1.2.1.1
  obtain ⟨e,d,r⟩ := H hx
  have hr := e.pos_re L₀.dom h.1.2
  refine ⟨H.correct.root L₀.dom V he,
    (Complex.differentiableAt_sqrt (Or.inl hr)).comp _ d,?_⟩
  intro hh
  rw [r hh,Complex.ofReal_re] at hr
  simp only [r hh,positive_sqrt_real hr]

lemma Link.phi (H : Link L₀ X M f₀) (q n : ℕ) :
    Link L₀ (phi A X q n) (fun t => Slate.phi q (M t)) (realPhi q f₀) := by
  intro he
  have h := he
  simp only [Plane.phi,Box.enlarge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,d,r⟩ := H h.2.1
  have hs := (e.small L₀.dom h.2.2).trans_lt (by norm_num : (1:ℝ)/2<1)
  exact ⟨H.correct.series_eval L₀.dom q n he,(phi_diff q hs).comp _ d,
    fun hh => by simp only [r hh,phi_real,realPhi]⟩


end PL01.Family.TwoQuery.Slate.Plane
