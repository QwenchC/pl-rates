import Papers.SlateExpr
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}
variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}

def Grid.real (A : Grid) (n : ℕ) : ℝ := (n:ℝ)/A.unit
def Grid.fixed (A : Grid) (n : ℕ) := A.constant n 0
def Grid.signed (A : Grid) (j : ℤ) : Jet :=
  match j with
  | .ofNat n => A.fixed n
  | .negSucc n => A.sub (A.fixed 0) (A.fixed (n+1))

lemma Frame.fixed (L : Frame A) (n : ℕ) :
    Link L (A.fixed n) (fun _ => (A.real n:ℂ)) (A.real n) := by
  refine fun h => ⟨L.sm.constant ?_ h,differentiableAt_const _,fun _ => rfl⟩
  rw [Grid.real,ofReal_div,ofReal_natCast,ofReal_natCast,mul_div_cancel₀ _ A.unitC,sub_self,
    norm_zero,Nat.cast_zero]
lemma Frame.signed (L : Frame A) (j : ℤ) :
    Link L (A.signed j) (fun _ => (j:ℂ)/A.unit) ((j:ℝ)/A.unit) := by
  cases j with
  | ofNat n =>
    simpa [Grid.signed,Grid.real] using L.fixed n
  | negSucc n =>
    simpa only [Grid.signed,Grid.real,Int.cast_negSucc,neg_div,Nat.cast_succ,Nat.cast_zero,
      zero_div,zero_sub,ofReal_div,ofReal_natCast,ofReal_zero,ofReal_add,ofReal_one] using
      (L.fixed 0).sub (L.fixed (n+1))

def Grid.predict (A : Grid) (p : ℕ) (z : ℂ) :=
  horner (2*A.d) (A.data 1 p) z/A.unit
lemma Grid.predict_diff (A : Grid) (p : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (A.predict p) z := by
  unfold predict horner
  fun_prop
lemma Grid.predict_real (A : Grid) (p : ℕ) (x : ℝ) :
    A.predict p x= ((A.predict p x).re:ℂ) := by
  apply Complex.ext
  · simp
  rw [ofReal_im]
  have he : A.predict p x=
      (↑((∑ i∈range (2*A.d),(A.data 1 p i:ℝ)*x^i)/(A.unit:ℝ)):ℂ) := by
    rw [predict,horner]
    push_cast
    rfl
  rw [he,ofReal_im]
lemma Frame.predict (L : Frame A) (p : ℕ) {t : ℝ}
    (hM : M L.t=L.z) (h : DifferentiableAt ℂ M L.t) (hr : L.real → L.z=t) :
    Link L (A.base p 0) (fun s => A.predict p (M s)) (A.predict p t).re := by
  intro _
  refine ⟨?_,(A.predict_diff _ _).comp _ h,fun hh => ?_⟩
  · have he := (base_ok L.sm p 0).ideal L.z L.u
    rw [model,rows_zero,add_zero] at he
    simp only [hM]
    exact he
  simp only [hM,hr hh]
  exact A.predict_real _ _

end PL01.Family.TwoQuery.Slate
