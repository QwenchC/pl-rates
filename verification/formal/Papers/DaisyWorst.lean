import Papers.DaisySingle
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)}
variable {U V : Block (N+1)} {s : Source (N+1)} {d : Cell} {r : Run (N+1)}

def lossesOf (s : Source (N+1)) : Set ℝ :=
  {r | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (F : Smooth E), ConvexPL s.p F ∧ F.f 0=1 ∧
        output F (policy s) N=r}
def worst (s : Source (N+1)) := sSup (lossesOf s)
structure Enclosed (s : Source (N+1)) (l u : ℝ) : Prop where
  lo : l < worst s
  hi : worst s ≤ u
  width : u-l=1/10^40

lemma lower_mem (h : Lower s x) : ∃ v ∈ lossesOf s,x < v := by
  obtain ⟨F,hF,h₀,hx⟩ := h
  exact ⟨_,⟨EuclideanSpace ℝ (Ix N),inferInstance,inferInstance,inferInstance,
    F,hF,h₀,rfl⟩,hx⟩

lemma enclose_actual (h : Lower s x) (u : Upper.{0} s y) (he : y-x=1/10^40) :
    Enclosed s x y := by
  have hy (v : ℝ) (hv : v ∈ lossesOf s) : v ≤ y := by
    obtain ⟨E,i,j,k,F,hf,h₀,rfl⟩ := hv
    exact @u E i j k F hf h₀
  obtain ⟨v,hv,hl⟩ := lower_mem h
  exact ⟨hl.trans_le (le_csSup ⟨y,fun _ hx => hy _ hx⟩ hv),csSup_le ⟨v,hv⟩ hy,he⟩

lemma Enclosed.digits {l u : ℝ} (h : Enclosed s l u) (hl : x ≤ l) (hu : u < x+1/10^17) :
    x < worst s ∧ worst s < x+1/10^17 := ⟨hl.trans_lt h.lo,h.hi.trans_lt hu⟩

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
