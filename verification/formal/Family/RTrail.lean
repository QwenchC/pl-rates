import Family.IPCross
import Family.OPlay
/-! Simple straight trails with optional slack on a supporting wall. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

/-- All objectives in this part have target zero. -/
def Model (D : ℝ) (F : Smooth E) : Prop :=
  Strong F 0 ∧ PL F (D/(1+D)) ∧ IsGLB (range F.f) 0

structure Pin (E : Type*) where
  x : E
  y : E
  loss : ℝ
  vel : E

def Pin.dir (p : Pin E) := p.y-p.x

def Pin.site (p : Pin E) (H : ℝ) : Site E :=
  ⟨p.x,H-p.loss+‖p.dir‖^2/2,-p.dir⟩

def Pin.line (p : Pin E) (H t : ℝ) : E := p.y+((1-t)*2*(H-p.loss)) • p.vel

def Fit (δ : ℝ) (i j : Pin E) : Prop :=
  let gap := j.loss-i.loss+⟪j.dir,i.y-j.y⟫
  (1 ≤ ⟪j.dir,i.vel⟫ ∧ 0 ≤ gap) ∨ (1-7*δ/4 ≤ ⟪j.dir,i.vel⟫ ∧ 49/16 ≤ gap)

section
omit [CompleteSpace E]

omit [InnerProductSpace ℝ E] in
@[simp] lemma Pin.energy (p : Pin E) (H : ℝ) : (p.site H).rest=H-p.loss := by
  simp [Site.rest,Pin.site]

omit [InnerProductSpace ℝ E] in
@[simp] lemma Pin.base (p : Pin E) (H : ℝ) : (p.site H).y=p.y := by
  simp [Site.y,Pin.site,dir]

lemma Pin.test_eq (i j : Pin E) (H t : ℝ) :
    (j.site H).test 0 (i.line H t) =
      H-i.loss-(j.loss-i.loss+⟪j.dir,i.y-j.y⟫)-(1-t)*2*(H-i.loss)*⟪j.dir,i.vel⟫ := by
  rw [Site.test,Pin.energy,Pin.base,line,add_sub_right_comm i.y]
  simp only [site,inner_neg_left,inner_add_right,real_inner_smul_right]
  ring

lemma Fit.test {i j : Pin E} {δ H t : ℝ} (h : Fit δ i j) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : H*δ^2=1) (he : i.loss ∈ Icc 0 H) :
    (j.site H).test 0 (i.line H t) ≤ t^2*(i.site H).rest := by
  have he' : 0 ≤ H-i.loss := sub_nonneg.mpr he.2
  have hl := mul_nonneg (sub_nonneg.mpr ht.2) he'
  rw [Pin.test_eq,Pin.energy]
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · linarith only [hb,mul_le_mul_of_nonneg_left ha hl,mul_nonneg (sq_nonneg (1-t)) he']
  · linarith only [hb,mul_le_mul_of_nonneg_left ha hl,hd,
      mul_nonneg (sq_nonneg (1-t-7*δ/4)) he',mul_nonneg (sq_nonneg δ) he.1]

lemma Pin.speed {p : Pin E} {δ H : ℝ} (hd : 0 < δ) (hs : H*δ^2=1)
    (he : p.loss ∈ Icc 0 H) (hn : ‖p.vel‖^2 ≤ 1/2) (s t : ℝ) :
    ‖p.line H s-p.line H t‖ ≤ |s-t| * (p.site H).radius (δ^2) := by
  have hv : 0 ≤ H-p.loss := sub_nonneg.mpr he.2
  have h : 2*(H-p.loss)*‖p.vel‖ ≤ √(2*(H-p.loss)/δ^2) := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have hl : (H-p.loss)*δ^2 ≤ 1 := by linarith only [hs,mul_nonneg he.1 (sq_nonneg δ)]
    have h' := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖p.vel‖)
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (h'.trans (by simpa using hn)) hv]
  rw [line,line,add_sub_add_left_eq_sub,←sub_smul,
    show (1-s)*2*(H-p.loss)-(1-t)*2*(H-p.loss)=(t-s)*(2*(H-p.loss)) by ring,
    norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(H-p.loss)),
    abs_sub_comm,mul_assoc,Site.radius,energy]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end

theorem place {ι : Type*} [Nonempty ι] (p : ι → Pin E) {δ H : ℝ} (hd : 0 < δ)
    (hs : H*δ^2=1) (he : ∀ i, (p i).loss ∈ Icc 0 H) (hn : ∀ i, ‖(p i).vel‖^2 ≤ 1/2)
    (ht : ∀ i j, Fit δ (p i) (p j)) :
    ∃ F : Smooth E, Model (δ^2) F ∧
      ∀ i, F.f (p i).x=H-(p i).loss+‖(p i).dir‖^2/2 ∧ F.g (p i).x= -(p i).dir := by
  have hh : Walks (δ^2) 0 (fun i => (p i).site H) (fun i => (p i).line H) := by
    refine ⟨fun i => ?_,fun i => ?_,fun i s _ t _ =>
      Pin.speed hd hs (he i) (hn i) s t,fun i t h j => (ht i j).test h hs (he i),?_⟩
    · rw [Pin.energy];exact sub_nonneg.mpr (he i).2
    · simp [Pin.line]
    · intro h;exact (lt_irrefl _ h).elim
  obtain ⟨F,hF⟩ := hh.sufficient (by positivity) le_rfl (by positivity)
  norm_num at hF
  exact ⟨F,⟨hF.1,hF.2.1,hF.2.2.1⟩,fun i => hF.2.2.2 _ (mem_range_self i)⟩
