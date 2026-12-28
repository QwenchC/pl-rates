import Papers.BerylModel
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

lemma restrict_plan {A B : Plan} {c : ℝ} (F : Part c J A)
    (hr : B.root=A.root) (ht : B.T=A.T) (hf : B.fee=A.fee) (ha : B.α=A.α)
    (hu : B.U=A.U) (hx : B.Xc=A.Xc)
    (ho : ∀ i,uses J i → 0< i → B.row i=A.row i)
    (hb : ∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 → B.turn i=A.turn i) :
    Part c J B ∧ score c B=score c A := by
  have hh (i : ℚ) (h : uses J i) (hi : i∈Set.Ioo (0:ℚ) 1) : B.bend i=A.bend i := by
    rw [Plan.bend,Plan.bend,hb i h hi,hf]
  have he : B.far=A.far := by rw [Plan.far,Plan.far,hf]
  refine ⟨?_,by rw [score,score,gain,gain,hr,hf,ha,hu,hx]⟩
  refine ⟨by rw [hf];exact F.cost,by rw [ha];exact F.extra,by rw [hr];exact F.root,
    by rw [hr,ht];exact F.bound,by rw [hu,hx];exact F.disk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i h hi;rw [ho i h hi];exact F.pos i h hi
  · intro i h hi;rw [hx,ha,ho i h hi];exact F.goal i h hi
  · intro i h hi j h' hj;rw [ho i h hi,ho j h' hj];exact F.cross i h hi j h' hj
  · intro i h hi;rw [he,ho i h hi];exact F.far i h hi
  · intro i h hi;rw [hb i h hi];exact F.rad i h hi
  · intro i h hi;rw [hb i h hi,ht];exact F.rate i h hi
  · intro i h hi;rw [hb i h hi];exact F.tip i h hi
  · intro i h hi j h' hj;rw [hb i h hi,hb j h' hj];exact F.step i h hi j h' hj
  · intro i h hi;rw [hh i h hi];exact F.floor i h hi
  intro i h hi j h' hj;rw [hh i h hi,ho j h' hj];exact F.source i h hi j h' hj

lemma needs (F : Part (p:ℝ) J A) (hp : 0≤(p:ℝ)) (hs : 0≤ score p A) :
    ∃ v : Bank J → ℝ,Block v ∧ Part p J (model p v) ∧ score p (model p v)=score p A := by
  choose f hf he using base_exists F hp hs
  choose g hg hq using coord_exists F hp hs
  let v : Bank J → ℝ := Sum.elim f fun j => g j.1 j.2
  have hb (j : Fin 6) : atBank p v j=globalAt A j := he j
  have hl (i : ℚ) (hu : uses J i) (hi : 0< i) (j : Fin 7) (hj : j.val<4 ∨ i<1) :
      atIndex p v i j=localAt A i j := by
    rw [atIndex,dite_eq_left (mem.mpr hu)]
    exact hq ⟨i,mem.mpr hu⟩ j hi hj
  refine ⟨v,?_,restrict_plan F (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) ?_ ?_⟩
  · rintro (j|⟨i,j⟩)
    · exact hf j
    exact hg i j
  · intro i hu hi
    simp only [model,hl i hu hi _ (Or.inl (by decide : (0:Fin 7).val<4)),
      hl i hu hi _ (Or.inl (by decide : (1:Fin 7).val<4)),
      hl i hu hi _ (Or.inl (by decide : (2:Fin 7).val<4)),
      hl i hu hi _ (Or.inl (by decide : (3:Fin 7).val<4))]
    rfl
  intro i hu hi
  simp only [model,hl i hu hi.1 4 (Or.inr hi.2),hl i hu hi.1 5 (Or.inr hi.2),
    hl i hu hi.1 6 (Or.inr hi.2)]
  rfl
end Outer

end PL01.Family.Coin.Noise.Compute
