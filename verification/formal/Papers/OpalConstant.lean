import Papers.OpalWide
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

lemma fixed_center (S : A.Small) (x : ℝ) (hp : (A.base n 0).p=A.pulse 1 0 k)
    (hk : k<radix 192) : (A.predict n x).re=A.real k := by
  have hh := (base_ok S n 0).val
  rw [hp] at hh
  have h₁ := Grid.hold_pulse S.single (show 0<A.cols 1 by rw [Grid.cols,one_mul];exact S.len)
    (by rw [Nat.zero_mod];exact S.deg) hk
  have he : ∀ i<2*A.d,A.data 1 n i=single 0 k i := by
    intro i hi
    have h₀ : i<A.cols 1 := by rwa [Grid.cols,one_mul]
    exact (hh.get h₀).symm.trans (h₁.get h₀)
  rw [Grid.predict,horner_congr he,horner_single S.len,pow_zero,mul_one,
    ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  rfl

def constantCheck (D : Patch A) (target : ℕ → ℕ) : Bool :=
  decide (2*A.unit≤10^8*D.delta) && (List.range A.n).all (fun i =>
    decide ((A.base (D.pred i) 0).p=A.pulse 1 0 (target i) ∧ target i<radix 192))

def central (A : Grid) (target : ℕ → ℕ) (w : Point A) : Prop :=
  ∀ i,|w i-A.real (target i.val)|<2/10^8

lemma Pin.tube (H : D.Tested F) {p q : Pin} (hp : p.inner D=true)
    (hq : q.inner D=true) (hx : x∈Icc p.val q.val) : D.interior x := by
  have h₀ : |D.coord p.val|<1 := inside H hp
  have h₁ : |D.coord q.val|<1 := inside H hq
  have hm : Monotone D.coord :=
    fun x y h => div_le_div_of_nonneg_right (sub_le_sub_right h _) H.span_pos.le
  exact abs_lt.mpr ⟨(abs_lt.mp h₀).1.trans_le (hm hx.1),(hm hx.2).trans_lt (abs_lt.mp h₁).2⟩

lemma Patch.Tested.central_root (H : D.Tested F) {target : ℕ → ℕ}
    (hc : constantCheck D target=true) (hx : D.interior x) {w : Point A}
    (he : central A target w) (hs : F.real A.n x w=0) : w=D.branch F x := by
  refine H.identify hx ?_ hs
  intro i
  simp only [constantCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have eh := hc.2 i.val (List.mem_range.mpr i.isLt)
  rw [Patch.centerline,Patch.main,fixed_center H.size _ eh.1 eh.2]
  refine (he i).le.trans ?_
  rw [Patch.r,Grid.real,div_le_div_iff₀ (by norm_num) A.up_real,mul_comm (D.delta:ℝ)]
  exact_mod_cast hc.1

end PL01.Family.TwoQuery.Slate
