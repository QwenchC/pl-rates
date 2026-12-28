import Papers.CragSetup
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Chain
variable (G : Chain S T L R)
include G

lemma outgoing (Y : Tick) (hy : R.time<Y.time)
    (hg : S.good Y) (hp : 0<Y.slope) (hd : S.k Y-S.k R≤S.tol)
    (hf : ∀ X∈T,S.line X Y) (hb : ∀ X∈T,S.line Y X) :
    Chain S (insert Y T) L Y := by
  have ht := S.gp.trans_le (G.large.trans hy.le)
  refine ⟨G.fin.insert _,mem_insert_of_mem _ G.left,mem_insert _ _,G.zero,
    G.large.trans hy.le,G.front,?_,?_,?_,?_,?_,?_⟩
  · exact forall_mem_insert.mpr ⟨hg,G.safe⟩
  · exact forall_mem_insert.mpr ⟨hp,G.pos⟩
  · exact forall_mem_insert.mpr ⟨⟨ht.le,le_rfl⟩,
      fun X hX => ⟨(G.range _ hX).1,(G.range _ hX).2.trans hy.le⟩⟩
  · exact forall_mem_insert.mpr ⟨fun e => (ht.ne' e).elim,G.low⟩
  · refine forall_mem_insert.mpr ⟨forall_mem_insert.mpr ⟨?_,hb⟩,
      fun X hX => forall_mem_insert.mpr ⟨hf _ hX,G.control _ hX⟩⟩
    simp [Spec.line,Spec.diff]
  intro x hx
  rcases lt_or_ge x R.time with ht|ht
  · obtain ⟨U,hU,V,hV,q⟩ := G.cover x ⟨hx.1,ht⟩
    exact ⟨U,mem_insert_of_mem _ hU,V,mem_insert_of_mem _ hV,q⟩
  exact ⟨R,mem_insert_of_mem _ G.right,Y,mem_insert _ _,ht,hx.2,
    (mul_nonpos_of_nonneg_of_nonpos kp.le (sub_nonpos.mpr (G.large.trans ht))).trans hp.le,hd⟩

lemma send (p : Label) :
    ∃ y>R.time,∀ X∈T,Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)≤
      S.k X+X.slope*(y-X.time) := by
  have h : ∀ᶠ y in atTop,∀ X∈T,Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)≤
      S.k X+X.slope*(y-X.time) := by
    apply (eventually_all_finite G.fin).mpr
    intro X hx
    have e := G.pos X hx
    filter_upwards [eventually_ge_atTop (X.time+
      (Mean.level S.ell p+S.diff (Mean.radius X.pt) (Mean.radius p)-S.k X)/X.slope)] with y hy
    rw [←le_sub_iff_add_le',div_le_iff₀ e] at hy
    linarith only [hy]
  exact ((eventually_gt_atTop _).and h).exists

lemma receive (y : ℝ) (h : ∀ X∈T,S.next X p) (hu : S.diff (Mean.radius p) 0<Mean.level S.ell p) :
    ∃ s>0, S.reserve ⟨p,y,s⟩ ∧ ∀ X∈T,S.line ⟨p,y,s⟩ X := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), S.reserve ⟨p,y,s⟩ := by
    have ht : ContinuousAt (fun s : ℝ => Mean.level S.ell p-s*y) 0 := by fun_prop
    exact ht.eventually (lt_mem_nhds (by simpa using hu))
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ X∈T,S.line ⟨p,y,s⟩ X := by
    apply (eventually_all_finite G.fin).mpr
    intro X hx
    have ht : ContinuousAt (fun s : ℝ => Mean.level S.ell p+s*(X.time-y)) 0 := by fun_prop
    have hl : S.k X+S.diff (Mean.radius p) (Mean.radius X.pt) < Mean.level S.ell p := by
      rw [S.diff_eq];exact h _ hx
    exact (ht.eventually (lt_mem_nhds (by simpa using hl))).mono fun _ e => le_of_lt e
  exact ((show ∀ᶠ s in 𝓝[>] (0:ℝ),0< s from self_mem_nhdsWithin).and ((he.and hh).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0)))).exists

lemma extend (h : ∀ X∈T,S.next X p) (hu : S.diff (Mean.radius p) 0<Mean.level S.ell p)
    (hg : Stable S.c S.data S.star p) (hd : Mean.level S.ell p-S.k R≤S.tol) :
    ∃ Y, Y.pt=p ∧ S.reserve Y ∧ Chain S (insert Y T) L Y := by
  obtain ⟨y,hy,hf⟩ := G.send p
  obtain ⟨s,hs,hv,hb⟩ := G.receive y h hu
  exact ⟨⟨p,y,s⟩,rfl,hv,G.outgoing _ hy hg hs hd hf hb⟩
end Chain

end PL01.Family.Coin.Noise.OracleGame.Ladder
