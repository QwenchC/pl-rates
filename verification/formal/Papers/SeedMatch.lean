import Papers.SeedContact
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}
lemma bi_match {a : ℝ} (h : a^2=1/2) (K η : ℝ) :
    Recipe.Match (bi a K η) (two (bi a K η).plan) := by
  have h₃ : a^3=a/2 := by linear_combination a*h
  have h₄ : a^4=1/4 := by linear_combination (a^2+1/2)*h
  have h₅ : a^5=a/4 := by linear_combination a*h₄
  have h₆ : a^6=1/8 := by linear_combination a^2*h₄+h/4
  constructor <;>
    simp only [Recipe.d,Recipe.dm,Recipe.plan,Recipe.data,Recipe.base,two,
      bi,Recipe.t,W] <;>
    ring_nf <;> simp only [h,h₃,h₄,h₅,h₆] <;> ring

lemma tri_match {a : ℝ} (h : a^2=1/2) (K η : ℝ) :
    Recipe.Match (tri a K η) (three (tri a K η).plan) := by
  have h₃ : a^3=a/2 := by linear_combination a*h
  have h₄ : a^4=1/4 := by linear_combination (a^2+1/2)*h
  have h₅ : a^5=a/4 := by linear_combination a*h₄
  have h₆ : a^6=1/8 := by linear_combination a^2*h₄+h/4
  constructor <;>
    simp only [Recipe.d,Recipe.dm,Recipe.plan,Recipe.data,Recipe.base,three,Plan.width,
      tri,Recipe.t,W] <;>
    ring_nf <;> simp only [h,h₃,h₄,h₅,h₆] <;> ring

end PL01.Family.Coin.Seeds
