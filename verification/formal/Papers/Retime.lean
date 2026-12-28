import Papers.LedgerRaw
/-! Reparameterized primal/dual pair. The new clock includes all wall charges. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
variable {A B C D : Entry E ι} {K : ℝ}

structure Trace (P : Arena E ι) (δ : ℝ) where
  X : ℝ → E
  K : ℝ
  S : ℝ
  e : ℝ → Entry E ι
  hn : 0 ≤ K
  hs : 0 < S
  route : P.Route X δ
  left : (e 0).1=0
  right : (e S).1=P.T
  slack0 : ∀ i, P.slack i 0 (X 0)<δ
  slackT : ∀ i, P.slack i P.T (X P.T)<δ
  clock : ∀ u ∈ Icc 0 S, stamp (e u)=u
  law : ∀ u ∈ Icc 0 S, ∀ v ∈ Icc 0 S, u ≤ v → Step P X δ K (e u) (e v)

namespace Dual
variable [FiniteDimensional ℝ E] (F : Dual P δ X L)

lemma bridge (hX : Continuous X) (hn : 0 ≤ K)
    (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ K) :
    Fill.Bridge (Step P X δ K) stamp (F.record '' Icc 0 P.T)
      (stamp (F.record 0)) (stamp (F.record P.T)) := by
  refine ⟨by unfold stamp amount;fun_prop,closed_step P hX δ K,?_,
    ⟨_,mem_image_of_mem _ P.beginAt,rfl⟩,⟨_,mem_image_of_mem _ P.finish,rfl⟩,
    fun h => h.up,fun h => h.eq hn,?_,?_⟩
  · constructor
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨(F.step hk P.beginAt ht ht.1).up,(F.step hk ht P.finish ht.2).up⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact (le_total s t).imp (F.step hk hs ht) (F.step hk ht hs)
  · intro W hW h
    exact bounded_graph hn h (hW (mem_image_of_mem _ P.beginAt))
  intro A B h h' hr
  rcases h.time.eq_or_lt with he|he
  · right
    have hz : (fuse A B).1 ∈ Icc (0:ℝ) P.T := ⟨h.start,h.time.trans h.stop⟩
    refine ⟨fuse A B,Step.refl _ _ _ _ _ hz,?_,?_,fun _ g g' => g.left g' he,
      fun _ g g' => g.right g' he⟩ <;> rw [stamp_fuse he] <;> linarith
  left
  obtain ⟨t,ht,ht'⟩ := exists_between he
  have hm : t ∈ Icc (0:ℝ) P.T := ⟨h.start.trans ht.le,ht'.le.trans h.stop⟩
  have hi := mem_image_of_mem F.record hm
  obtain ⟨ha,hb⟩ := hr _ hi
  have ha' := ha.resolve_right (fun hw => ht.not_ge hw.time)
  have hb' := hb.resolve_left (fun hw => ht'.not_ge hw.time)
  exact ⟨_,hi,ha'.up.lt_of_ne (fun h => ht.ne (congrArg Prod.fst (ha'.eq hn h))),
    hb'.up.lt_of_ne (fun h => ht'.ne (congrArg Prod.fst (hb'.eq hn h)))⟩

theorem trace {Z : ℝ → E} (h : P.Route Z 0)
    (hd : 0 < δ) (hlt : ‖P.y-P.x‖ < P.T) : Nonempty (Trace P δ) := by
  have hδ : P.Route Z δ := ⟨h.1,h.2.1,h.2.2.1,fun i t ht => (h.2.2.2 i t ht).trans hd.le⟩
  obtain ⟨W,M,H⟩ := Arena.shortest hδ
  obtain ⟨Y,hY,hB⟩ := H.extend
  obtain ⟨D⟩ := separate hB h hd hlt
  obtain ⟨K,hK,hk⟩ := hB.pilot.normal_bound
  have hb := D.bridge hY hK.le hk
  have hu := D.step hk P.beginAt P.finish P.ht.le
  have hp : 0 < stamp (D.record P.T) := by
    rw [← D.first]
    exact hu.up.lt_of_ne (fun he => P.ht.ne (congrArg Prod.fst (hu.eq hK.le he)))
  obtain ⟨f,hf,hg,he⟩ := hb.fill
  rw [D.first] at hf hg
  have h0 := he _ (mem_image_of_mem D.record P.beginAt)
  rw [D.first] at h0
  refine ⟨⟨Y,K,stamp (D.record P.T),f,hK.le,hp,
    ⟨hB.pilot.start,hB.hit,fun _ hs _ ht => hB.pilot.short hs ht,hB.clears⟩,
    by rw [h0];rfl,by rw [he _ (mem_image_of_mem D.record P.finish)];rfl,
    ?_,?_,hf,hg⟩⟩
  · intro i
    rw [hB.pilot.start,← h.1];exact (h.2.2.2 i 0 P.beginAt).trans_lt hd
  intro i
  rw [hB.hit,← h.2.1];exact (h.2.2.2 i _ P.finish).trans_lt hd
end Dual

end PL01.Family.Interp.Billiard
