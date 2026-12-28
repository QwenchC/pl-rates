import Papers.MeanArc
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

namespace Adjusted
variable (G : Adjusted c A d ε u)
include G
lemma budget_increase : A.fee<cutoff A d ε := by
  have hd := G.pos
  have he := G.small
  rw [cutoff]
  exact lt_add_of_pos_right _ (by positivity)

lemma indexed (hs : Star c A p) (hi : 0< i) (hu : (i:ℝ)<u) :
    let q := node (cutoff A d ε) (knot A d ε i).2.1 (knot A d ε i).2.2
    Admissible c A q ∧ ε≤ slack q p := by
  have hv := G.inside hi hu
  have hw : (i:ℝ)∈Icc (0:ℝ) 1 := ⟨by exact_mod_cast hi.le,hu.le.trans G.domain.2.le⟩
  have h := turn_ok G.good hv
  have hb := bump G.pos G.small hw
  have he : ε≤cutoff A d ε-((A.turn i).k+increment d ε i)-(A.fee-(A.turn i).k) := by
    unfold cutoff
    linarith only [hb.2]
  have hp := h.back G.good hs.lim
  dsimp only [knot]
  refine ⟨(raise_node G.good hs h (G.small.trans_le he)).1,?_⟩
  rw [node_gap hs.zi] at hp ⊢
  unfold level at hp ⊢
  linarith only [hp,he]

lemma segment (hs : Star c A p) : Segment c A p (cutoff A d ε) (trace A d ε u) := by
  let T := fun x : ℝ × ℝ × ℝ => node (cutoff A d ε) x.2.1 x.2.2
  have ht : Continuous T := by unfold T node zeroRow;fun_prop
  have hh (C : Set Label) (hc : IsClosed C) (h : ∀ i : ℚ,0< i → (i:ℝ)<u →
      T (knot A d ε i)∈C) : ∀ y∈curve A d ε u,T y∈C := by
    have he : curve A d ε u ⊆ T ⁻¹' C := by
      refine closure_minimal ?_ (hc.preimage ht)
      rintro _ ⟨i,hi,rfl⟩
      exact h i hi.1 hi.2
    exact fun _ hy => he hy
  refine ⟨G.compact.image continuous_snd,G.budget_increase,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨⟨rfl,?_,?_,?_,?_⟩,?_⟩
  · exact hh {x | 0≤height x} (isClosed_le continuous_const height_cont)
      (fun i hi hu => (G.indexed hs hi hu).1.hl) y hy
  · exact hh {x | 0≤radius x} (isClosed_le continuous_const radius_cont)
      (fun i hi hu => (G.indexed hs hi hu).1.hr) y hy
  · simp [node,zeroRow,price,radius]
  · intro j hj
    exact hh {x | front c A x j} (isClosed_le continuous_const (slack_aff _).cont)
      (fun i hi hu => (G.indexed hs hi hu).1.compare _ hj) y hy
  exact G.small.trans_le (hh {x | ε≤ slack x p} (isClosed_le continuous_const (slack_aff _).cont)
    (fun i hi hu => (G.indexed hs hi hu).2) y hy)

theorem prepare (hc : 0≤c) (hw : 0≤w) (hn : 0<ν) :
    ∃ (p : Label) (f g : ℝ × ℝ), Star c A p ∧ (0,f)∈curve A d ε u ∧ (u,g)∈curve A d ε u ∧
      Prepared (raiseMenu (catalogue c A
        (family (cutoff A d ε) (trace A d ε u) p f g w) p) ν) := by
  obtain ⟨p,hs⟩ := pick_star G.good
  obtain ⟨f,hf⟩ := G.at_index (left_mem_Icc.mpr G.domain.1.le)
  obtain ⟨g,hg⟩ := G.at_index (right_mem_Icc.mpr G.domain.1.le)
  have e : f∈trace A d ε u := ⟨(0,f),hf,rfl⟩
  have h : g∈trace A d ε u := ⟨(u,g),hg,rfl⟩
  exact ⟨p,f,g,hs,hf,hg,((G.segment hs).catalogue hc G.good hs e h hw).prepare hn⟩
end Adjusted

end PL01.Family.Coin.Noise.Mean
