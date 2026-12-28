import Papers.ModeWitness
import Papers.ModeClosure
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Frame
variable (L : Frame p ℓ)
def RoundOK (z : ℝ) :=
  ∀ B : Seed p ℓ (L.rβ z) (L.rL z), B.Radial → B.z=z → B.S (-z)=L.α z →
    B.F (-z)=z*L.d z → ∃ A c,Seed.Radial.Legal B A c
def StraightOK (z : ℝ) :=
  ∀ B : Seed p ℓ (L.sβ z) (L.sL z), B.Straight → B.z=z → B.v=L.o z/z →
    ∃ A,Seed.Straight.Legal B A
def Funded (t : ℝ) := ∀ z∈Ioo (0:ℝ) t,L.RoundOK z ∧ L.StraightOK z

variable {L}
namespace Join
variable (j : L.Join t)
include j

lemma radial_upper (h : x∈Ioo (L.rβ 0) (L.rβ t)) (H : L.Funded t) :
    Upper p ℓ x (1/L.L0 t x) := by
  obtain ⟨z,hz,rfl⟩ := j.rr.onto _ (Ioo_subset_Icc_self h)
  have hs : z∈Ioo (0:ℝ) t :=
    ⟨hz.1.lt_of_ne (fun e => h.1.ne (congrArg L.rβ e)),
     hz.2.lt_of_ne (fun e => h.2.ne (congrArg L.rβ e))⟩
  obtain ⟨B,D,h1,h2,h3⟩ :=
    (j.spot hz).round_witness hs.1 (j.open_pos (Ioo_subset_Ico_self hs))
  obtain ⟨A,c,hA⟩ := (H _ hs).1 B D h1 h2 h3
  rw [L0,j.l_eval hz]
  exact D.upper hA

lemma line_upper (h : x∈Ioo (L.rβ t) (cut ℓ)) (H : L.Funded t) :
    Upper p ℓ x (1/L.L0 t x) := by
  obtain ⟨z,hz,rfl⟩ := j.sr.onto _ (Ioo_subset_Icc_self h)
  have hs : z∈Ioo (0:ℝ) t := by
    refine ⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩
    · intro e;rw [← e,line_zero] at h;exact lt_irrefl _ h.2
    intro e;rw [e,← j.β_eq] at h;exact lt_irrefl _ h.1
  obtain ⟨B,D,h1,h2⟩ :=
    (j.spot hz).straight_witness hs.1 (j.open_pos (Ioo_subset_Ico_self hs))
  obtain ⟨A,hA⟩ := (H _ hs).2 B D h1 h2
  rw [L0,j.r_eval j.L_eq hz]
  exact D.upper hA

theorem upper (h : x∈Ioo (L.rβ 0) (cut ℓ)) (H : L.Funded t) :
    Upper p ℓ x (L.amp t x) := by
  rw [amp,j.center (Ioo_subset_Icc_self h)]
  rcases lt_trichotomy x (L.rβ t) with hx|rfl|hx
  · exact j.radial_upper ⟨h.1,hx⟩ H
  · have he : 0<L.rβ t := by linarith [h.1,L.radial_zero.1]
    have hp := j.inv_pos he
    rw [j.center (Ioo_subset_Icc_self h)] at hp
    have hc := j.cL.continuousAt (Icc_mem_nhds h.1 h.2)
    apply upper_closed (d:=fun r => 1/L.L0 t r) he
      (continuousAt_const.div hc hp.ne').continuousWithinAt
    filter_upwards [Ioo_mem_nhdsGT h.2] with y hy
    exact j.line_upper hy H
  exact j.line_upper ⟨hx,h.2⟩ H

theorem sharp (H : L.Funded t) (hb : 0<β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (L.amp t β^(2*N)) :=
  j.all_sharp hb (fun h => j.upper h H) N
end Join
end Frame
end PL01.Family.PG.Transfer
