import Papers.MeanMix
import Papers.MeanRegular
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

abbrev Arc := Set (ℝ × ℝ)

structure Segment (c : ℝ) (A : Plan) (s : Label) (L : ℝ) (D : Arc) : Prop where
  compact : IsCompact D
  lifted : A.fee<L
  nodes : ∀ d∈D,Admissible c A (node L d.1 d.2) ∧ 0< slack (node L d.1 d.2) s

def family (L : ℝ) (D : Arc) (p : Label) (f g : ℝ × ℝ) (w : ℝ) : Set Label :=
  {p,zeroRow L 0 0} ∪ (fun d : ℝ × ℝ => node L d.1 d.2) '' D ∪
    join L g.1 g.2 p '' Icc 0 1 ∪ bridge L f.1 f.2 '' Icc w 1

def catalogue (c : ℝ) (A : Plan) (S : Set Label) (p : Label) : Menu :=
  {base c A with zeros:=S,star:=p}

lemma ready (hc : 0≤c) (F : Valid c A) (hs : Star c A p) (hS : IsCompact B)
    (hp : p∈B) (hf : ∃ l,zeroRow l 0 0∈B) (hm : ∀ q∈B,Stable c A p q) :
    Raw (catalogue c A B p) := by
  have hx : A.Xc≤c := by
    apply le_of_sq_le_sq _ hc
    linarith only [F.disk,sq_nonneg A.U]
  refine ⟨hc,hx,F.extra,hS,fun _ h => (hm _ h).zi,hp,hs.lim,fun _ h => (hm _ h).touch,
    hf,F.pos,?_,?_⟩
  · rintro q (h|⟨i,hi,rfl⟩)
    · have ht := hm q h
      change (base c A).target (idx q)≤(base c A).gain q
      rw [Menu.target,Menu.gain,ht.zi]
      simpa [Real.sqrt_sq yp.le] using ht.target
    exact base_goal F hi
  intro j hj q hq
  rcases hq with h|⟨i,hi,rfl⟩
  · have ht := hm q h
    rw [ht.zi,sub_zero]
    exact ht.compare j hj
  exact cross_bound F hi hj

variable {D : Arc} {f g : ℝ × ℝ}
lemma Segment.catalogue (G : Segment c A p L D) (hc : 0≤c) (F : Valid c A)
    (hs : Star c A p) (hf : f∈D) (hg : g∈D) (hw : 0≤w) :
    Raw (Mean.catalogue c A (family L D p f g w) p) := by
  have hh : Admissible c A (zeroRow L 0 0) ∧ 0< slack (zeroRow L 0 0) p := by
    have he := higher F hs (far_ok F) (sub_pos.mpr G.lifted)
    simpa [height,price,radius,zeroRow] using he
  apply ready hc F hs
  · unfold family
    exact (((((Set.finite_singleton (zeroRow L 0 0)).insert p).isCompact).union
      (G.compact.image (by unfold node zeroRow;fun_prop))).union
      (isCompact_Icc.image (by unfold join node zeroRow ramp;fun_prop))).union
        (isCompact_Icc.image (by unfold bridge node zeroRow;fun_prop))
  · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  · exact ⟨L,Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_singleton_iff.mpr rfl))))⟩
  intro q hq
  rcases hq with ((h|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩
  · rcases Set.mem_insert_iff.mp h with rfl|he
    · exact ⟨hs.toAdmissible,fun _ => rfl⟩
    rw [Set.mem_singleton_iff.mp he]
    exact ⟨hh.1,fun e => False.elim (hh.2.ne e.symm)⟩
  · have he := G.nodes v hv
    exact ⟨he.1,fun e => False.elim (he.2.ne e.symm)⟩
  · exact join_ok F hs (G.nodes g hg).1 (G.nodes g hg).2 hv
  exact bridge_ok F hs hh.1 hh.2 (G.nodes f hf).1 (G.nodes f hf).2 ⟨by linarith only [hw,hv.1],hv.2⟩

end PL01.Family.Coin.Noise.Mean
