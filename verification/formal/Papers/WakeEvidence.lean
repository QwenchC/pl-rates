import Papers.WakeSites
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

open Interp
variable {s₀ : Site E} {D : ι → Site E}

theorem Priced.row_test (K : Priced M δ (rowGaps δ s₀ D) A)
    (h : Gram M G) (hG : ∀ i,(D i).g=(-δ) • G i) (hn : 0≤ s₀.rest) :
    (∃ P,RowPath δ s₀ D P) ↔ s₀.rest≤A.t^2/2 := by
  rw [←dur_sq hn,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),
    sq_le_sq₀ (show 0≤dur s₀ from sqrt_nonneg _) K.tp.le,←K.exactTest h (show 0≤dur s₀ from sqrt_nonneg _)]
  exact ⟨fun ⟨_,h⟩ => ⟨_,h.to_test K.pos hG⟩,fun ⟨_,h⟩ => ⟨_,h.to_path K.pos hG hn⟩⟩

theorem Priced.arbitrary (K : Priced M δ H A)
    (h : Gram N G) (hG : ∀ i,(D i).g=(-δ) • G i)
    (hX : RowPath δ s₀ D X) :
    s₀.rest≤bound δ A N (rowGaps δ s₀ D) := by
  have e := K.global h (show 0≤dur s₀ from sqrt_nonneg _) (hX.to_test K.pos hG)
  rwa [dur_sq hX.nn] at e

omit [DecidableEq ι] [Fintype ι] in
lemma walks_rows (_hd : 0<δ) :
    (∃ P,Walks (δ^2) 0 D P) ↔ ∀ i,∃ X,RowPath δ (D i) D X := by
  constructor
  · rintro ⟨P,h⟩ i
    exact ⟨_,h.nn i,h.tip i,h.travel i,h.test i⟩
  intro h
  choose P hP using h
  exact ⟨P,fun i => (hP i).nn,fun i => (hP i).tip,fun i => (hP i).lip,
    fun i => (hP i).paid,fun h => (lt_irrefl _ h).elim⟩

omit [DecidableEq ι] [Fintype ι] in
lemma interpolate [Nonempty ι] [CompleteSpace E] (hd : 0<δ) (D : ι → Site E) :
    (∃ F : Smooth E,Realizes F (δ^2/(1+δ^2)) 0 (Set.range D)) ↔
      ∀ i,∃ X,RowPath δ (D i) D X := by
  have h := walks_iff (sq_pos_of_pos hd) (m:=0) le_rfl (by positivity) D
  norm_num at h
  exact h.trans (walks_rows hd)

end PL01.Family.Coin.Fixed.Core.Saddle
