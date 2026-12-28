import Papers.KeelExit
import Papers.KeelStart
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

theorem Prefix.done (K : Prefix R C M₀ W k l n Z G)
    (acc : Access M₀ N k l) (hE : N+1≤finrank ℝ E) : Lower R M₀ := by
  induction ht : N-n generalizing n C W Z G with
  | zero => have := K.age;omega
  | succ i ih =>
    obtain ⟨V,e,A⟩ := K.log.reserve acc K.age
    rcases (show n+1≤N from K.age).eq_or_lt with he|he
    · exact K.finish A he hE
    let p : Ix N := ⟨n+1,by omega⟩
    have hp : p.val=n+1 := rfl
    obtain ⟨U,hu,hx⟩ := select R Z G (query C.fn M₀ (n+1)) hp
    rw [←K.axes] at hx
    rcases le_or_gt ‖U‖ R.rad with h|h
    · obtain ⟨D,W',Z',H,K'⟩ := K.advance A hE he hp hu h hx
      exact ih K' (by omega)
    exact K.escape acc A hE he hp hu h hx

theorem hard (R : Schedule N) (acc : Access M₀ N k l) (hE : N+1≤finrank ℝ E) :
    Lower R M₀ := by
  obtain ⟨C,W,G,K⟩ := initial_log R acc
  exact K.done acc hE

theorem free (R : Schedule N) (M₀ : Alg E) (h : 2*N+2≤finrank ℝ E) : Lower R M₀ :=
  hard R ⟨unrestricted (fun _ : Unit => M₀),by simp [Oracle.Ill.Batch.cap];omega⟩ (by omega)

theorem zero_first (R : Schedule N) (hM : M₀ []=0) (h : 2*N+1≤finrank ℝ E) : Lower R M₀ :=
  hard R ⟨from_zero (fun _ : Unit => hM),by simp [Oracle.Ill.Batch.cap];omega⟩ (by omega)

theorem in_span (R : Schedule N) (hM : Spans M₀) (h : N+1≤finrank ℝ E) : Lower R M₀ :=
  hard R ⟨span_budget (fun _ : Unit => hM),by simp [Oracle.Ill.Batch.cap];omega⟩ h

lemma lower (R : Schedule N) : R.prize≤detValue (R.δ^2/(1+R.δ^2)) N := by
  apply le_trans _ (Coin.Finite.at_dim _ (by decide : 0<1) N (2*N+2))
  apply le_csInf ⟨1,Coin.Finite.risks_one _ (by decide)⟩
  rintro _ ⟨_,M,c,_,he,hb⟩
  obtain ⟨F,hF,h₀,hl⟩ := free R (M 0) (by simp [Coin.Finite.Space])
  have hv := hb F hF h₀
  rw [Fin.sum_univ_one] at he hv
  rw [he,one_mul] at hv
  exact hl.trans hv

end PL01.Family.Coin.Fixed.Core.Star.Play
