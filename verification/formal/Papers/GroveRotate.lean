import Papers.GroveLink
import Papers.SlateRotate
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Complex
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ} {m : ℕ}
def localAngle (A : Grid) (X : Box) (n : ℕ) :=
  Plane.mul A X (Plane.phi A (Plane.mul A X X) 0 n)
lemma Link.localAngle (H : Link L₀ X M f₀) (n : ℕ) :
    Link L₀ (Plane.localAngle A X n) (fun t => Slate.localAngle (M t)) (Real.arctan f₀) := by
  intro he
  have hh := (H.mul ((H.mul H).phi 0 n)) he
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hx
  have hi : (Plane.phi A (Plane.mul A X X) 0 n).ok=true := by
    simp only [Plane.localAngle,Plane.mul,Bool.and_eq_true] at he
    exact he.1.2
  simp only [Plane.phi,Box.enlarge,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hs := ((H.mul H).correct hi.2.1).small L₀.dom hi.2.2
  have hj : ‖M L₀.t‖<1 := by
    rw [norm_mul] at hs
    nlinarith
  have ht : X.ok=true := by
    simp only [Plane.localAngle,Plane.mul,Bool.and_eq_true] at he
    exact he.1.1
  change M L₀.t*Slate.phi 0 (M L₀.t*M L₀.t)=_
  rw [← sq,← arc hj,(H ht).2.2 hx,Complex.ofReal_arctan]

lemma Link.positive (H : Link L₀ X M f₀) (hx : X.ok=true) (hp : 0<Plane.positive A X) (h : L₀.real) :
    0<f₀ := by
  have hr := (H hx).1.pos_re L₀.dom hp
  rwa [(H hx).2.2 h,ofReal_re] at hr
lemma Link.negative (H : Link L₀ X M f₀) (hx : X.ok=true) (hp : 0<Plane.negative A X) (h : L₀.real) :
    f₀<0 := by
  have hr := (H hx).1.neg_re L₀.dom hp
  rwa [(H hx).2.2 h,ofReal_re] at hr

def rotate (A : Grid) (m n k : ℕ) (X Z : Box) :=
  let r := Plane.rat A m n
  let d := Plane.add A (Plane.nat A 1) (Plane.mul A r X)
  let t := Plane.quot A (Plane.sub A X r) d Z
  let u := Plane.add A (Plane.anchor A m n) (Plane.localAngle A t k)
  {u with ok := u.ok && (d.ok && decide (0<Plane.positive A d) && decide (0< n))}

lemma Frame.one (L : Frame A) : Link L (Plane.nat A 1) (fun _ => 1) 1 := by
  simpa only [Nat.cast_one] using L.nat 1
lemma Frame.fraction (L : Frame A) (m n : ℕ) :
    Link L (Plane.rat A m n) (fun _ => (((m:ℝ)/n:ℝ):ℂ)) ((m:ℝ)/n) := by
  simpa only [ofReal_div,ofReal_natCast] using L.rat m n
lemma Frame.anchor (L : Frame A) (m : ℕ) (h : 0< n) :
    Link L (Plane.anchor A m n) (fun _ => (Real.arctan ((m:ℝ)/n):ℂ)) (Real.arctan ((m:ℝ)/n)) :=
  fun he => ⟨L.dom.anchor m h he,differentiableAt_const _,fun _ => rfl⟩

lemma Link.rotate (H : Link L₀ X M f₀) (V : Safe A L₀.z L₀.u Z β) (m n k : ℕ) :
    Link L₀ (Plane.rotate A m n k X Z) (fun t => Slate.rotate ((m:ℝ)/n) (M t))
      (Real.arctan f₀) := by
  let r := Plane.rat A m n
  let d := Plane.add A (Plane.nat A 1) (Plane.mul A r X)
  let t := Plane.quot A (Plane.sub A X r) d Z
  let u := Plane.add A (Plane.anchor A m n) (Plane.localAngle A t k)
  have hr := L₀.fraction m n
  have hd := L₀.one.add (hr.mul H)
  have ht := ((H.sub hr).quot hd V).localAngle k
  intro he
  have h : u.ok=true ∧ (d.ok=true ∧ 0<Plane.positive A d) ∧ 0< n := by
    change (u.ok && (d.ok && decide (0<Plane.positive A d) && decide (0< n)))=true at he
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using he
  obtain ⟨hs,hc,hv⟩ := ((L₀.anchor m h.2.2).add ht) h.1
  refine ⟨hs.flag _,hc,?_⟩
  intro hR
  rw [angle_shift (hd.positive h.2.1.1 h.2.1.2 hR)]
  exact hv hR


end PL01.Family.TwoQuery.Slate.Plane
