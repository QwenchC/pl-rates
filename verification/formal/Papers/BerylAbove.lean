import Papers.BerylUpper
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

lemma high (hp : 0≤(p:ℝ)) (h : run p J q n=true) : H p < q := by
  obtain ⟨A,F,he⟩ := attained hp
  have hn : 0≤ score p A := (H_pos hp).le.trans_eq he.symm
  obtain ⟨v,hv,hm,hx⟩ := needs (F.part J) hp hn
  rw [←he,←hx]
  exact (screen p J q).good _ h hv hm

lemma high_complete (hp : 0≤(p:ℝ)) (hq : H p<q) :
    ∃ J n,run p J q n=true := by
  obtain ⟨J,hJ⟩ := ((finite_limit hp).eventually (gt_mem_nhds hq)).exists
  have he (w : Bank J → ℝ) (_ : Block w) :
      Part p J (read p (Sum.elim (fun _ : Empty => (0:ℝ)) w)) →
      score p (read p (Sum.elim (fun _ : Empty => (0:ℝ)) w))<q := fun h =>
    lt_of_le_of_lt (le_csSup (part_bdd hp J) ⟨_,h,rfl⟩) hJ
  obtain ⟨n,d,h⟩ := (screen p J q).complete he
  have : d=Empty.elim := funext fun i => i.elim
  subst d
  exact ⟨J,n,h⟩

def above (p q : ℚ) (i : ℕ) :=
  ((Encodable.decode i : Option (Finset ℚ × ℕ)).map fun x => run p x.1 q x.2).getD false

lemma above_iff (hp : 0≤(p:ℝ)) :
    (∃ n,above p q n=true) ↔ H p < q := by
  constructor
  · rintro ⟨n,hn⟩
    unfold above at hn
    cases h : (Encodable.decode n : Option (Finset ℚ × ℕ)) with
    | none => simp [h] at hn
    | some c =>
      simp only [h,Option.map_some,Option.getD_some] at hn
      exact high hp hn
  intro he
  obtain ⟨J,n,hr⟩ := high_complete hp he
  exact ⟨Encodable.encode (J,n),by simpa only [above,Encodable.encodek,Option.map_some,Option.getD_some] using hr⟩
end Outer

end PL01.Family.Coin.Noise.Compute
