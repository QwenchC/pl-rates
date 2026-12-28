import Papers.GentianChain
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Path

def observe (r : V) (S : Data) (i : Fin 3) := (S i).point r
def trip (r : V) (S : Data) (L : Fin 3 → List V) (i : Fin 3) (j : ℕ) :=
  V.geom r (track (S i).start (L i) j)

def valid (r : V) (k : ℕ) (s : Raw) (S : Data) (l : List V) :=
  decide (0≤ s.e ∧ l.length=k) && check r k s S 0 s.start l

variable {r : V} {S : Data} {L : Fin 3 → List V}
lemma valid_iff {s : Raw} {l : List V} (h : valid r k s S l=true) :
    (0≤ s.e ∧ l.length=k) ∧ check r k s S 0 s.start l=true := by
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using h

lemma inner (hr : r.nonneg=true) (hk : 0<k)
    (H : ∀ i, valid r k (S i) S (L i)=true) :
    InnerGrid 1 0 (observe r S) k (nodeTime k) (trip r S L) := by
  have hs i := valid_iff (H i)
  have hed (i : Fin 3) {j : ℕ} (hj : j<k) : edge r k (S i) S j
      (track (S i).start (L i) j) (track (S i).start (L i) (j+1))=true := by
    simpa only [zero_add] using all_edges (hs i).2 (n:=j) (by rwa [(hs i).1.2])
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [observe,Raw.rest_eq]
    exact_mod_cast (hs i).1.1
  · intro i
    exact Raw.tip _ _
  · intro i j hj
    have he := hed i hj
    rw [edge,Bool.and_eq_true] at he
    exact valid_speed hr hk hj (hs i).1.1 (of_decide_eq_true he.1)
  · intro i j hj l
    have hw := all_walls (hs i).2 (n:=j) (by rwa [(hs i).1.2])
    rw [zero_add,walls] at hw
    exact valid_wall hr hk (of_decide_eq_true (each hw l))
  · intro hc
    exact (lt_irrefl _ hc).elim
  intro i j hj l
  have he := hed i hj
  rw [edge,Bool.and_eq_true] at he
  exact valid_mid hr hk (of_decide_eq_true (each he.2 l))

def update (v w : Raw) (m n : ℤ) := decide (0< n ∧
  V.scale n w.p=(V.scale n v.p).minus (V.scale m v.g))

lemma exact_update {v w : Raw} {m n : ℤ} (r : V) (h : update v w m n=true) :
    (w.point r).x=(v.point r).x-((m:ℝ)/n) • (v.point r).g := by
  obtain ⟨hn,he⟩ := of_decide_eq_true h
  have h₁ := congrArg (V.geom r) he
  rw [V.geom_scale,V.geom_minus,V.geom_scale,V.geom_scale] at h₁
  have hp : (n:ℝ)≠0 := by positivity
  apply smul_right_injective _ hp
  dsimp only
  rw [smul_sub,smul_smul,mul_div_cancel₀ _ hp]
  exact h₁
end Path

end PL01.Family.Interp.Table.Example
