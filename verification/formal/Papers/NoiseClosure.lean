import Papers.NoiseExtract
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}
variable {ι : Type} {l : Filter ι} {f : ι → Plan}

structure RowLimit (l : Filter ι) (r : ι → Row) (q : Row) : Prop where
  lft : Tendsto (fun t => (r t).l) l (𝓝 q.l)
  p : Tendsto (fun t => (r t).p) l (𝓝 q.p)
  rgt : Tendsto (fun t => (r t).r) l (𝓝 q.r)
  e : Tendsto (fun t => (r t).e) l (𝓝 q.e)

lemma cross_limit [l.NeBot] {s t : ι → Row} {S T : Row}
    (hs : RowLimit l s S) (ht : RowLimit l t T)
    (h : ∀ᶠ k in l,Cross i j (s k) (t k)) : Cross i j S T := by
  have h₁ := (((ht.p.sub hs.p).add (ht.rgt.pow 2)).sub (hs.rgt.mul ht.rgt)).add
    (ht.e.const_mul ((1+(j:ℝ))*(j-i:ℚ)))
  have h₂ := (hs.lft.sub ht.lft).const_mul (1+(j:ℝ))
  exact le_of_tendsto_of_tendsto h₁ h₂ h

namespace Converges
variable (G : Converges l f A)
include G
lemma line (hi : 0< i) : RowLimit l (fun t => (f t).row i) (A.row i) :=
  ⟨G.rowl i hi,G.rowp i hi,G.rowr i hi,G.rowe i hi⟩

lemma bend (hv : v∈Ioo (0:ℚ) 1) : RowLimit l (fun t => (f t).bend v) (A.bend v) :=
  ⟨(G.fee.sub (G.turnk v hv)).add ((((G.turnr v hv).pow 2).const_mul a).div_const 2),
   ((G.turnr v hv).pow 2).const_mul (-β),G.turnr v hv,tendsto_const_nhds⟩

lemma value (c : ℝ) : Tendsto (fun t => score c (f t)) l (𝓝 (score c A)) :=
  (((G.root.const_mul L).sub G.fee).sub (G.α.const_mul (2*a))).add
    (((G.U.add_const c).const_mul m).add (G.Xc.const_mul n))

theorem close [l.NeBot] (F : Net c l f) : Valid c A := by
  have hh := F.ok ∅
  have one (i : ℚ) : uses {i} i := Or.inr (by simp)
  have two (i j : ℚ) : uses {i,j} i ∧ uses {i,j} j := ⟨Or.inr (by simp),Or.inr (by simp)⟩
  refine ⟨ge_of_tendsto G.fee (hh.mono fun _ h => h.cost),
    ge_of_tendsto G.α (hh.mono fun _ h => h.extra),
    ge_of_tendsto G.root (hh.mono fun _ h => h.root),
    le_of_tendsto_of_tendsto (G.root.pow 4) G.T (hh.mono fun _ h => h.bound),
    le_of_tendsto ((G.U.pow 2).add (G.Xc.pow 2)) (hh.mono fun _ h => h.disk),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have e := (F.ok {i}).mono fun _ h => h.pos i (one i) hi
    exact ⟨ge_of_tendsto (G.rowl i hi) (e.mono fun _ h => h.1),
      ge_of_tendsto (G.rowr i hi) (e.mono fun _ h => h.2.1),
      ge_of_tendsto (G.rowe i hi) (e.mono fun _ h => h.2.2)⟩
  · intro i hi
    have x := ((((G.Xc.const_mul (i:ℝ)).mul_const X).const_add (c*Y)).sub_const
      (c*√(Y^2+(i:ℝ)^2*X^2))).const_mul (a*X)
    have y := ((G.rowp i hi).add (((G.rowr i hi).pow 2).const_mul β)).add (G.α.const_mul (i:ℝ))
    exact le_of_tendsto_of_tendsto x y ((F.ok {i}).mono fun _ h => h.goal i (one i) hi)
  · intro i hi j hj
    exact cross_limit (G.line hi) (G.line hj) ((F.ok {i,j}).mono fun _ h =>
      h.cross i (two i j).1 hi j (two i j).2 hj)
  · intro j hj
    have r : RowLimit l (fun t => (f t).far) A.far :=
      ⟨G.fee,tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
    exact cross_limit r (G.line hj) ((F.ok {j}).mono fun _ h => h.far j (one j) hj)
  · intro v hv
    exact ge_of_tendsto (G.turnr v hv) ((F.ok {v}).mono fun _ h => h.rad v (one v) hv)
  · intro v hv
    exact le_of_tendsto_of_tendsto ((G.T.const_mul κ).mul_const (1-(v:ℝ))) (G.turnb v hv)
      ((F.ok {v}).mono fun _ h => h.rate v (one v) hv)
  · intro v hv
    exact le_of_tendsto_of_tendsto (((G.turnb v hv).const_mul (v:ℝ)).add
      (((G.turnr v hv).pow 2).div_const 2)) (G.turnk v hv)
      ((F.ok {v}).mono fun _ h => h.tip v (one v) hv)
  · intro v hv w hw
    have x := (G.turnk w hw).add ((((G.turnr w hw).sub (G.turnr v hv)).pow 2).div_const 2)
    have y := (G.turnk v hv).add ((G.turnb v hv).mul_const ((w:ℝ)-v))
    exact le_of_tendsto_of_tendsto x y ((F.ok {v,w}).mono fun _ h =>
      h.step v (two v w).1 hv w (two v w).2 hw)
  · intro v hv
    exact ge_of_tendsto (G.bend hv).lft ((F.ok {v}).mono fun _ h => h.floor v (one v) hv)
  intro v hv j hj
  exact cross_limit (G.bend hv) (G.line hj) ((F.ok {v,j}).mono fun _ h =>
    h.source v (two v j).1 hv j (two v j).2 hj)
end Converges

end PL01.Family.Coin.Noise
