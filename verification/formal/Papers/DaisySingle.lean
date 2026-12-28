import Papers.DaisyPrices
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

variable {U₀ : Track (N+1)}
def mid (N : ℕ) : Ix N := ⟨N/2,by omega⟩

def dataOK (s : Source (N+1)) (U : Track (N+1)) :=
  (multB s).pos && U.t.pos && (tally U.first).pos &&
    allFin (fun i => ((pricesB (mid N) s.step (multB s) U).ζ i).nn)

def upperNumber (s : Source (N+1)) (U : Track (N+1)) :=
  endpointB s.step (multB s) U+(pricesB (mid N) s.step (multB s) U).fee s.rows (zero N)

lemma make (hs : s.Verified) (hn : 0 < N) (ht : Tied U₀ A)
    (hr : ∃ B I, Route B s.delta I A ∧ (∀ i,0 < Saddle.coef B Finset.univ i))
    (h : dataOK s U₀=true) :
    Data (mid N) s.step (multB s) U₀ s.delta (mult s) A ∧ Dual (mid N) s.delta (mult s) A := by
  simp only [dataOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm,hw⟩,hf⟩,hz⟩ := h
  have ht₀ : Data (mid N) s.step (multB s) U₀ s.delta (mult s) A :=
    ⟨hs.hδ,mult_ok _,ht,hw,hf,hs.hd⟩
  exact ⟨ht₀,by unfold mid;dsimp;omega,hs.hd,(mult_ok s).pos hm,
    (tally_ok ht.first).pos hf,hr,fun i => (ht₀.bounds.ζ i).nn (of_all hz i)⟩

def upperOK (s : Source (N+1)) (r : Run (N+1)) (n : ℕ) :=
  let U := (r.finish s.step).state
  r.passed s.block s.step && modest s.rows && dataOK s U &&
    (upperNumber s U).le (Cell.lift n)

def Upper (s : Source (N+1)) (x : ℝ) :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), ConvexPL s.p F → F.f 0=1 → output F (policy s) N ≤ x

theorem upper (hs : s.Verified) (hn : 0 < N) {n : ℕ} (h : upperOK s r n=true) :
    Upper s (value n) := by
  simp only [upperOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp,hm⟩,hd⟩,hx⟩ := h
  obtain ⟨h₀,A,hA,ht⟩ := Run.valid hs.base s.original hs.hd hs.hδ hp
  obtain ⟨u,v⟩ := make hs hn ht ⟨_,_,hA,h₀.positive⟩ hd
  intro E _ _ _ F hf f₀
  exact v.single hs.p (modest_ok s.increments hm) hf f₀
    ((u.end_ok.add (u.bounds.fee s.increments (zero_ok N))).le (Cell.exactValue _) hx)

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
