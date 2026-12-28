import Papers.KerriaCases
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
variable (H : A.Data p ℓ)
include H
lemma target (hx : x∈A.D) : IsGLB (A.F '' A.D) 0 := by
  let s := A.F '' A.D
  have hs : s.Nonempty := ⟨_,mem_image_of_mem _ hx⟩
  have he : 0∈lowerBounds s := by rintro _ ⟨y,hy,rfl⟩; exact H.nn _ hy
  let r := |ℓ|+1
  have hr : 0<r := by unfold r;positivity
  have ht : 0<ℓ+r := by unfold r;linarith [neg_le_abs ℓ]
  have h : (r+p)*sInf s/r≤ sInf s := by
    apply le_csInf hs
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨u,hu,hh⟩ := H.envelope hr ht hy
    rw [div_le_iff₀ hr,mul_comm (A.F y)]
    apply le_trans _ hh
    exact mul_le_mul_of_nonneg_left ((csInf_le ⟨0,he⟩ (mem_image_of_mem _ hu)).trans
      (le_add_of_nonneg_right (mul_nonneg hr.le (by unfold sqdist;positivity)))) (add_pos hr H.hp).le
  rw [div_le_iff₀ hr] at h
  have h₀ := nonpos_of_mul_nonpos_right (show p*sInf s≤0 by linarith) H.hp
  exact ⟨he,fun _ hb => (le_csInf hs hb).trans h₀⟩
end Split

namespace Outer
def one (p ℓ β : ℝ) := sSup (ratios p ℓ β 1)

lemma maximum (hp : 0<p) (hu : p≤1) (hl : -1≤ℓ) (hg : ℓ≤p) (hb : 0<β) :
    ∃ D : ℝ,∀ n : ℕ,IsGreatest (ratios p ℓ β n) (D^(2*n)) := by
  rcases hg.eq_or_lt with rfl|he
  · exact ⟨_,(strong hp hu hb).worst⟩
  rcases hu.eq_or_lt with rfl|hi
  · exact ⟨_,(unit hl he.le hb).worst⟩
  obtain ⟨L,t,_,hh⟩ := Transfer.Domain.sharp_all ⟨hp,hi,hl,he⟩
  exact ⟨_,hh β hb⟩

lemma one_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : Split E} {x y : E} (H : A.Data p ℓ) (hu : p≤1) (hl : -1≤ℓ)
    (hg : ℓ≤p) (hb : 0<β) (T : A.Update β x y) : A.F y≤one p ℓ β*A.F x := by
  rcases (H.nn x T.1).eq_or_lt with e|hp
  · rw [(Split.stationary H T.1 e.symm hb).mp T,← e,mul_zero]
  obtain ⟨D,h⟩ := maximum H.hp hu hl hg hb
  have ha : A.F y/A.F x∈ratios p ℓ β 1 := by
    let X (i : ℕ) := if i=0 then x else y
    refine ⟨E,_,_,_,A,X,H,Split.target H T.1,T.1,hp,?_,rfl⟩
    intro i hi
    have : i=0 := by omega
    subst i;exact T
  rw [one,(h 1).csSup_eq]
  exact (div_le_iff₀ hp).mp ((h 1).2 ha)

theorem schedule {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : Split E} (H : A.Data p ℓ) (hu : p≤1) (hl : -1≤ℓ) (hg : ℓ≤p)
    (b : ℕ → ℝ) (X : ℕ → E) (N : ℕ)
    (hb : ∀ i<N,0<b i) (hx : ∀ i<N,A.Update (b i) (X i) (X (i+1))) :
    A.F (X N)≤(∏ i∈Finset.range N,one p ℓ (b i))*A.F (X 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ht := hb n (Nat.lt_succ_self _)
    have hs := hx n (Nat.lt_succ_self _)
    have hn : 0≤one p ℓ (b n) := by
      obtain ⟨D,h⟩ := maximum H.hp hu hl hg ht
      rw [one,(h 1).csSup_eq,mul_one];exact sq_nonneg _
    apply (one_step H hu hl hg ht hs).trans
    rw [Finset.prod_range_succ,mul_comm _ (one _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => hb i (by omega))
      (fun i hi => hx i (by omega))) hn
end Outer

end PL01.Family.PG
