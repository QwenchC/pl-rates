import Papers.BlockCount
namespace PL01.Family.BoxProof

structure Load where
  size : ℕ
  val : ℕ

def Load.join (a b : Load) := Load.mk (a.size+b.size) (a.val+b.val)
def Load.prod (a b : Load) := Load.mk (a.size*b.size) (a.val*b.val)
def Load.power (a : Load) (n : ℕ) := Load.mk (a.size^n) (a.val^n)
def Load.num (n : ℕ) := Load.mk n n
def Load.var (g : Radix) (d : Idx) := Load.mk 1 (place g d)

def Codes (g : Radix) (p : Point) (d : Idx) (A : Load) (x : ℝ) :=
  ∃ L : List Idx,(∀ e∈L,e≤d) ∧ L.length=A.size ∧ (L.map (place g)).sum=A.val ∧ (L.map (mon p)).sum=x

variable {g : Radix} {e f d : Idx} {p : Point} {L M : List Idx}
variable {A B : Load} {x y : ℝ}

lemma place_mul (g : Radix) (e f : Idx) : place g (e+f)=place g e*place g f := by
  rw [place,place,place,← pow_add]
  congr 1
  simp only [slot,Prod.fst_add,Prod.snd_add]
  ring

lemma mon_mul (p : Point) (e f : Idx) : mon p (e+f)=mon p e*mon p f := by
  simp only [mon,Prod.fst_add,Prod.snd_add,pow_add]
  ring

def pairs (L M : List Idx) := L.flatMap fun e => M.map (e+·)

lemma sum_pairs {R : Type*} [Semiring R] (h : Idx → R) (hh : ∀ e f, h (e+f)=h e*h f) :
    ((pairs L M).map h).sum=(L.map h).sum*(M.map h).sum := by
  induction L with
  | nil => simp [pairs]
  | cons e L ih =>
    simp only [pairs,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
      Function.comp_def,hh,List.sum_map_mul_left,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    rw [ih]

namespace Codes
lemma add (a : Codes g p d A x) (b : Codes g p d B y) : Codes g p d (A.join B) (x+y) := by
  obtain ⟨L,hl,h1,h2,h3⟩ := a
  obtain ⟨M,hm,h4,h5,h6⟩ := b
  refine ⟨L++M,fun e h => (List.mem_append.mp h).elim (hl e) (hm e),?_⟩
  simp [Load.join,h1,h2,h3,h4,h5,h6]

lemma mul (a : Codes g p e A x) (b : Codes g p f B y) : Codes g p (e+f) (A.prod B) (x*y) := by
  obtain ⟨L,hl,h1,h2,h3⟩ := a
  obtain ⟨M,hm,h4,h5,h6⟩ := b
  refine ⟨pairs L M,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp ht
    obtain ⟨j,hjm,rfl⟩ := List.mem_map.mp hj
    exact add_le_add (hl i hi) (hm j hjm)
  · simp [pairs,List.length_flatMap,List.sum_replicate,Load.prod,h1,h4]
  · rw [sum_pairs _ (place_mul g),h2,h5];rfl
  rw [sum_pairs _ (mon_mul p),h3,h6]

lemma num (g : Radix) (p : Point) (n : ℕ) : Codes g p 0 (Load.num n) n := by
  refine ⟨List.replicate n 0,?_⟩
  simp [Load.num,List.sum_replicate,mon,place,slot]

lemma atom (g : Radix) (p : Point) (d : Idx) : Codes g p d (Load.var g d) (mon p d) :=
  ⟨[d],by simp [Load.var]⟩

lemma power (a : Codes g p e A x) (n : ℕ) : Codes g p (n • e) (A.power n) (x^n) := by
  induction n with
  | zero => simpa [Load.power,Load.num] using num g p 1
  | succ n ih => simpa only [succ_nsmul,Load.power,Load.prod,pow_succ] using ih.mul a

end Codes

end PL01.Family.BoxProof
