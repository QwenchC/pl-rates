import Papers.TraceCut
/-! At every point of a completed jump both limiting velocities are optimal. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}

lemma Wins.blend_two (hx : Wins x z) (hy : Wins y z) (hr : r ∈ Icc (0:ℝ) 1) :
    Wins (blend r x y) z := by
  refine wins_iff.mpr ⟨hx.1,?_⟩
  intro w hw
  have h₁ := (wins_iff.mp hx).2 w hw
  have h₂ := (wins_iff.mp hy).2 w hw
  simp only [gain,blend,inner_add_left,real_inner_smul_left] at h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left h₂ hr.1]

namespace Trace
variable (H : Trace P δ)
def Balanced := ∀ s ∈ H.J,
    (∃ z, Wins (H.U s) z ∧ H.Prior s z) ∧ (∃ z, Wins (H.U s) z ∧ H.Post s z)

lemma at_ends (hs : s ∈ H.J) (C : H.Cut s) : C.a ∈ H.J ∧ C.b ∈ H.J := by
  have aux (t : ℝ) (ht : t ∈ H.I) (he : H.τ t=H.τ s) : t ∈ H.J := by
    exact ⟨ht.1.lt_of_ne (by rintro rfl;linarith [H.τ0,H.positive_time hs]),
      ht.2.lt_of_ne (by rintro h;rw [h,H.τT] at he;linarith [H.time_lt hs])⟩
  exact ⟨aux _ C.ha C.left,aux _ C.hb C.right⟩

lemma winners [ProperSpace E] (hs : s ∈ H.J) (C : H.Cut s) :
    (∃ z, Wins C.entry.2.2 z ∧ H.Prior s z) ∧ (∃ z, Wins C.entry.2.2 z ∧ H.Post s z) := by
  obtain ⟨ha,hb⟩ := H.at_ends hs C
  have h₁ (t : ℝ) (ht : t ∈ Ico (0:ℝ) C.a) : H.τ t < H.τ C.a := by
    have ht' : t ∈ H.I := ⟨ht.1,ht.2.le.trans C.ha.2⟩
    exact (H.increasing ht' C.ha ht.2.le).lt_of_ne (fun e =>
      ht.2.not_ge (C.least _ ht' (e.trans C.left)))
  have h₂ (t : ℝ) (ht : t ∈ Ioc C.b H.S) : H.τ C.b < H.τ t := by
    have ht' : t ∈ H.I := ⟨C.hb.1.trans ht.1.le,ht.2⟩
    exact (H.increasing C.hb ht' ht.1.le).lt_of_ne (fun e =>
      ht.1.not_ge (C.most _ ht' (e.symm.trans C.right)))
  obtain ⟨x,hx,hx'⟩ := H.before ha h₁
  obtain ⟨y,hy,hy'⟩ := H.after hb h₂
  have a₁ := H.flat_prior C.ha C.hb C.ord C.same hx'
  have a₂ := H.flat_post C.ha C.hb C.ord C.same hy'
  have h1 := gain_le (H.U C.b) hx.1
  have h2 := gain_le (H.U C.a) hy.1
  have h3 : Wins (H.U C.b) x :=
    ⟨hx.1,by linarith only [a₁,a₂,hx.2,hy.2,h1,h2]⟩
  have h4 : Wins (H.U C.a) y :=
    ⟨hy.1,by linarith only [a₁,a₂,hx.2,hy.2,h1,h2]⟩
  have hr := C.rate (H.incl hs)
  refine ⟨⟨x,hx.blend_two h3 hr,?_⟩,⟨y,h4.blend_two hy hr,?_⟩⟩
  · simpa only [Prior,G,N,Y,C.left] using hx'
  simpa only [Post,G,N,Y,C.right] using hy'

lemma balanced [ProperSpace E] : H.sew.Balanced := by
  intro s hs
  have ht : H.sew.τ s=H.τ s := H.straight_time _
  have hu : H.sew.U s=(H.exists_cut (H.incl hs)).some.entry.2.2 :=
    congrArg (fun p : Entry E ι => p.2.2) (H.straight_at (H.incl hs))
  have hy : H.sew.Y s=H.Y s := congrArg H.X ht
  simpa only [Prior,Post,G,N,hu,hy,ht] using
    H.winners (s:=s) hs (H.exists_cut (H.incl hs)).some

lemma contact (h : H.Balanced) (hs : s ∈ H.J) (hw : 0 < H.W s)
    (i : ι) (hi : H.G i s=0) : ⟪H.N i s,H.V s⟫=P.a*H.τ s := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h s hs
  unfold V
  exact le_antisymm (by rw [← hy.dir hw];exact hy' i hi)
    (by rw [← hx.dir hw];exact hx' i hi)

end Trace

end PL01.Family.Interp.Billiard
