import Papers.StepHard
import Papers.StepLimit
import Papers.CoreGuarantee
import Papers.FiniteValue
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

namespace Scale
variable (d : Scale R δ A)
include d

theorem free (M : Alg E) (h : 2*N+2 ≤ finrank ℝ E) : Guaranteed M N δ A := by
  exact hard ⟨unrestricted (fun _ : Unit => M),by simp [Oracle.Ill.Batch.cap];omega⟩ d

theorem zero (hM : M []=0) (h : 2*N+1 ≤ finrank ℝ E) : Guaranteed M N δ A := by
  exact hard ⟨from_zero (fun _ : Unit => hM),by simp [Oracle.Ill.Batch.cap];omega⟩ d

theorem span (hM : Spans M) (h : N+1 ≤ finrank ℝ E) : Guaranteed M N δ A := by
  exact hard ⟨span_budget (fun _ : Unit => hM),by simp [Oracle.Ill.Batch.cap];omega⟩ d

theorem lower : goal δ A N ≤ Coin.Finite.finiteValue (δ^2/(1+δ^2)) 1 N := by
  apply le_trans _ (Coin.Finite.at_dim _ (by decide : 0<1) N (2*N+2))
  apply le_csInf ⟨1,Coin.Finite.risks_one _ (by decide)⟩
  rintro _ ⟨_,M,c,_,he,hb⟩
  obtain ⟨F,hF,h0,hl⟩ := d.free (M 0) (by simp [Coin.Finite.Space])
  have hv := hb F hF h0
  rw [Fin.sum_univ_one] at he hv
  rw [he,one_mul] at hv
  exact hl.trans hv

end Scale

end PL01.Family.Coin.Fixed.Core.Steps
