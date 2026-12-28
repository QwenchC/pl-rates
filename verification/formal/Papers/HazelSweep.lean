import Papers.HazelMatch
import Papers.CedarSimple
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
variable {A : Grid} {D E B C : Patch A} {F : System} {P : List Rule} {x y t s : ℝ}
  {v : ℝ → Point A} {Q : ℝ → Point A → Prop}

lemma Sweep.join (H : Sweep F P Q D E) (K : Sweep F P Q B C)
    (ht : E.touches B) (hj : E.joint B=true) : Sweep F P Q D C := by
  have hl : D.left<B.left := H.order.trans_eq ht.eq
  have hr : E.right<C.right := ht.eq.trans_lt K.order
  refine ⟨H.start,K.finish,H.order.trans hr,?_⟩
  intro v hv he
  obtain ⟨hu,hv'⟩ := H.collect v (fun t h => hv t ⟨h.1,h.2.trans hr.le⟩) he
  have hg := hv'.trans (H.finish.join_at K.start.toTested ht hj)
  rw [ht.eq] at hg
  obtain ⟨hw,he'⟩ := K.collect v (fun t h => hv t ⟨hl.le.trans h.1,h.2⟩) hg
  refine ⟨?_,he'⟩
  intro t h
  rcases le_total t E.right with hu'|hu'
  · exact hu _ ⟨h.1,hu'⟩
  exact hw _ ⟨ht.eq.symm.trans_le hu',h.2⟩

def board : Grid := ⟨5,9,128⟩
lemma room : Room board := by constructor <;> decide +kernel
lemma adapts {n : ℕ} : Adapt board ⟨13,n,128⟩ :=
  ⟨room,rfl,by change 5≤2*13;decide +kernel⟩

def Audit (F : System) (D : Patch A) (J : Guide) :=
  ∀ s, |s|≤1/2 → J.okay (args (D.time s) (D.root F s))

lemma resolve {n : ℕ} {D : Patch ⟨13,n,128⟩} {J : Guide} {p : Proof}
    (H : Verified D F P) (hp : J.verify board D p=true) : Audit F D J :=
  fun _ hs => J.accept adapts (by decide +kernel) (by decide +kernel) H.toTested hs hp

lemma Sweep.transfer (H : Sweep F P Q D E) (T : Strip F P D E)
    (hs : s∈Icc D.left E.right) : Q s (T.path.choose s) :=
  (H.collect _ T.path.choose_spec.1 T.path.choose_spec.2.1).1 s hs

end PL01.Family.TwoQuery.Slate.Plane
