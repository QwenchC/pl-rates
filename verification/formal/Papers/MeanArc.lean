import Papers.MeanCatalogue
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
variable {A : Plan}

def increment (d ε v : ℝ) := ε*(1+d*(v-v^2/4))
def cutoff (A : Plan) (d ε : ℝ) := A.fee+ε*(2+d)
def knot (A : Plan) (d ε : ℝ) (v : ℚ) : ℝ × ℝ × ℝ :=
  (v,(A.turn v).k+increment d ε v,(A.turn v).r)
def curve (A : Plan) (d ε u : ℝ) :=
  closure (knot A d ε '' {v : ℚ | 0<v ∧ (v:ℝ)<u})
def trace (A : Plan) (d ε u : ℝ) : Arc := Prod.snd '' curve A d ε u

structure Adjusted (c : ℝ) (A : Plan) (d ε u : ℝ) : Prop where
  good : Valid c A
  pos : 0<d
  scale : d^2=A.T
  small : 0<ε
  domain : u∈Ioo (0:ℝ) 1

namespace Adjusted
variable (G : Adjusted c A d ε u)
include G

lemma inside (hi : 0< i) (hu : (i:ℝ)<u) : i∈Ioo (0:ℚ) 1 :=
  ⟨hi,by exact_mod_cast hu.trans G.domain.2⟩

omit G in
lemma bump (hd : 0<d) (he : 0<ε) (hv : v∈Icc (0:ℝ) 1) :
    ε≤ increment d ε v ∧ increment d ε v≤ε*(1+d) := by
  have h₁ : 0≤v-v^2/4 := by nlinarith only [hv.1,hv.2]
  have h₂ : v-v^2/4≤1 := by linarith only [hv.2,sq_nonneg v]
  unfold increment
  constructor
  · linarith only [mul_nonneg (mul_nonneg he.le hd.le) h₁]
  linear_combination ε*d*h₂

lemma budget {v : ℚ} (hv : v∈Ioo (0:ℚ) 1) :
    0≤(A.turn v).k ∧ (A.turn v).k≤A.fee/(1-a) ∧ (A.turn v).r^2/2≤(A.turn v).k := by
  have hx : 0<(v:ℝ) := by exact_mod_cast hv.1
  have hy : (v:ℝ)<1 := by exact_mod_cast hv.2
  have hb := (mul_nonneg (mul_nonneg kp.le G.good.t)
    (sub_nonneg.mpr hy.le)).trans (G.good.rate v hv)
  have hr : (A.turn v).r^2/2≤(A.turn v).k :=
    (le_add_of_nonneg_left (mul_nonneg hx.le hb)).trans (G.good.tip v hv)
  have hf := G.good.floor v hv
  simp only [Plan.bend] at hf
  have ha := ap
  exact ⟨(by positivity : 0≤(A.turn v).r^2/2).trans hr,
    (le_div_iff₀ (sub_pos.mpr au)).mpr (by linear_combination hf+a*hr),hr⟩

lemma compact : IsCompact (curve A d ε u) := by
  let B := A.fee/(1-a)
  have hc : IsCompact (Icc (0:ℝ) u ×ˢ Icc (0:ℝ) (B+ε*(1+d)) ×ˢ Icc (0:ℝ) (1+2*B)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro _ ⟨i,hi,rfl⟩
  have hx : 0<(i:ℝ) := by exact_mod_cast hi.1
  have hv := G.inside hi.1 hi.2
  obtain ⟨hk,hu,hr⟩ := G.budget hv
  obtain ⟨h₁,h₂⟩ := bump G.pos G.small ⟨hx.le,hi.2.le.trans G.domain.2.le⟩
  have he : (A.turn i).r≤1+2*B := by
    unfold B
    nlinarith only [hu,hr,sq_nonneg ((A.turn i).r-1/2)]
  exact ⟨⟨hx.le,hi.2.le⟩,⟨add_nonneg hk (G.small.le.trans h₁),add_le_add hu h₂⟩,G.good.rad i hv,he⟩

lemma at_index (hv : v∈Icc 0 u) :
    ∃ x : ℝ × ℝ,(v,x)∈curve A d ε u := by
  have hm : v∈Prod.fst '' curve A d ε u := by
    by_contra he
    have h := (G.compact.image continuous_fst).isClosed.isOpen_compl.mem_nhds
      (show v∈(Prod.fst '' curve A d ε u)ᶜ from he)
    obtain ⟨l,r,⟨hl,hr⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
    have hw : max 0 l < min u r := by
      exact lt_min (max_lt G.domain.1 (hl.trans_le hv.2))
        (max_lt (hv.1.trans_lt hr) (hl.trans hr))
    obtain ⟨i,hi,hu⟩ := exists_rat_btwn hw
    obtain ⟨hi₀,hil⟩ := max_lt_iff.mp hi
    obtain ⟨hi₁,hir⟩ := lt_min_iff.mp hu
    exact hh ⟨hil,hir⟩ ⟨_,subset_closure ⟨i,⟨by exact_mod_cast hi₀,hi₁⟩,rfl⟩,rfl⟩
  obtain ⟨⟨z,p⟩,hz,rfl⟩ := hm
  exact ⟨p,hz⟩
end Adjusted

end PL01.Family.Coin.Noise.Mean
