import Papers.SpruceMatch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Delta
lemma read_at (he : e∈Ioc (0:ℝ) mark) :
    ReadAt shape readrate e := by
  have h := regular (domain (Ioc_subset_Icc_self he))
  exact ⟨smooth he,(solve he).1,rfl,gross he,h.germ_rate,h.rate_pos,h.rate_down⟩
theorem panel : Panel 0 p₃ (shape ∘ coordinate) (readrate ∘ coordinate) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pOrder
  exact Panel.by_coord (by linarith) (by linarith) (by linarith)
    (fun _ h => read_at (dBound h))
    (fun _ h => Same.of_eq (smallMatch h))
end Delta

namespace Gamma
lemma read_at (he : e∈Icc Delta.mark mark) :
    ReadAt shape readrate e := by
  have h := regular (domain he)
  exact ⟨smooth he,(solve he).1,rfl,gross he,h.germ_rate,h.rate_pos,h.rate_down⟩
theorem panel : Panel p₃ p₂ (shape ∘ coordinate) (readrate ∘ coordinate) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pOrder
  exact Panel.by_coord (by linarith) (by linarith) (by linarith)
    (fun _ h => read_at (gBound h))
    (fun _ h => Same.of_eq (secondMatch h))
end Gamma

namespace Beta
lemma read_at (he : e∈Icc Gamma.mark mark) :
    ReadAt shape readrate e := by
  have h := regular (domain he)
  exact ⟨smooth he,(solve he).1,rfl,gross he,h.germ_rate,h.rate_pos,h.rate_down⟩
theorem panel : Panel p₂ p₁ (shape ∘ coordinate) (readrate ∘ coordinate) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pOrder
  exact Panel.by_coord (by linarith) (by linarith) (by linarith)
    (fun _ h => read_at (bBound h))
    (fun _ h => thirdMatch h)
end Beta

namespace Alpha
lemma read_at (he : e∈Icc Beta.mark 1) :
    ReadAt shape readrate e := by
  have h := regular (domain he)
  exact ⟨smooth he,(solve he).1,rfl,gross he,h.germ_rate,h.rate_pos,h.rate_down⟩
theorem panel : Panel p₁ (1/2) (shape ∘ coordinate) (readrate ∘ coordinate) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pOrder
  exact Panel.by_coord (by linarith) (by linarith) (by linarith)
    (fun _ h => read_at (aBound h))
    (fun _ h => Same.of_eq (fourthMatch h))
end Alpha

end PL01.Family.TwoQuery.Slate
