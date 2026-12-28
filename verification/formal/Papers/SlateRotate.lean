import Papers.SlateLocal
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

def rotate (r : ℝ) (z : ℂ) :=
  (Real.arctan r:ℂ)+localAngle ((z-r)/(1+r*z))

def Grid.rotate (A : Grid) (m n k : ℕ) (X Z : Jet) :=
  let r := A.rat m n
  let d := A.add (A.nat 1) (A.mul r X)
  let t := A.quot (A.sub X r) d Z
  let u := A.add (A.anchor m n) (A.localAngle t k)
  {u with ok := u.ok && (d.ok && decide (0<A.positive d) && decide (0< n))}

lemma Frame.one (L : Frame A) : Link L (A.nat 1) (fun _ => 1) 1 := by
  simpa only [Nat.cast_one] using L.nat 1
lemma Frame.fraction (L : Frame A) (m n : ℕ) :
    Link L (A.rat m n) (fun _ => (((m:ℝ)/n:ℝ):ℂ)) ((m:ℝ)/n) := by
  simpa only [ofReal_div,ofReal_natCast] using L.rat m n
lemma Frame.anchor (L : Frame A) (m : ℕ) (h : 0< n) :
    Link L (A.anchor m n) (fun _ => (Real.arctan ((m:ℝ)/n):ℂ)) (Real.arctan ((m:ℝ)/n)) :=
  fun he => ⟨L.sm.anchor m h he,differentiableAt_const _,fun _ => rfl⟩

lemma Link.rotate (H : Link L₀ X M f₀) (V : Correct A L₀.z L₀.u Z γ) (m n k : ℕ) :
    Link L₀ (A.rotate m n k X Z) (fun t => Slate.rotate ((m:ℝ)/n) (M t))
      (Real.arctan f₀) := by
  let r := A.rat m n
  let d := A.add (A.nat 1) (A.mul r X)
  let t := A.quot (A.sub X r) d Z
  let u := A.add (A.anchor m n) (A.localAngle t k)
  have hr := L₀.fraction m n
  have hd := L₀.one.add (hr.mul H)
  have ht := ((H.sub hr).quot hd V).localAngle k
  intro he
  have h : u.ok=true ∧ (d.ok=true ∧ 0<A.positive d) ∧ 0< n := by
    change (u.ok && (d.ok && decide (0<A.positive d) && decide (0< n)))=true at he
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using he
  obtain ⟨hs,hc,hv⟩ := ((L₀.anchor m h.2.2).add ht) h.1
  refine ⟨hs.flag _,hc,?_⟩
  intro hR
  rw [angle_shift (hd.positive h.2.1.1 h.2.1.2 hR)]
  exact hv hR

end PL01.Family.TwoQuery.Slate
