import Papers.BlockOrder
namespace PL01.Family.BoxProof

variable {g : Radix} {e f d : Idx} {p : Point} {L M : List Idx}
variable {A B : Load} {x y : ℝ}

def unitX : Idx := (1,0,0)
def unitY : Idx := (0,1,0)
def unitZ : Idx := (0,0,1)
def den (p : Point) (e : Idx) := mon (1+p) e
def weight (g : Radix) (e : Idx) := (Load.num 1).join (Load.var g e)
def pad (g : Radix) (e : Idx) :=
  (((weight g unitX).power e.1).prod ((weight g unitY).power e.2.1)).prod
    ((weight g unitZ).power e.2.2)

lemma Codes.weaken (a : Codes g p e A x) (h : e≤d) : Codes g p d A x := by
  obtain ⟨L,l,he⟩ := a
  exact ⟨L,fun i hi => (l i hi).trans h,he⟩

lemma code_weight (g : Radix) (p : Point) (e : Idx) :
    Codes g p e (weight g e) (1+mon p e) := by
  have hh : (0:Idx)≤e := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  simpa [weight] using ((Codes.num g p 1).weaken hh).add (Codes.atom g p e)

lemma code_pad (g : Radix) (p : Point) (e : Idx) : Codes g p e (pad g e) (den p e) := by
  have hv := (((code_weight g p unitX).power e.1).mul
    ((code_weight g p unitY).power e.2.1)).mul ((code_weight g p unitZ).power e.2.2)
  have he : e.1 • unitX + e.2.1 • unitY + e.2.2 • unitZ=e := by
    ext <;> simp [unitX,unitY,unitZ]
  rw [he] at hv
  simpa [den,mon,unitX,unitY,unitZ,pad] using hv

lemma den_pos (hp : 0≤p) (e : Idx) : 0<den p e := by
  have h1 : 0≤p.1 := hp.1
  have h2 : 0≤p.2.1 := hp.2.1
  have h3 : 0≤p.2.2 := hp.2.2
  simp only [den,mon,Prod.fst_add,Prod.snd_add,Prod.fst_one,Prod.snd_one]
  positivity

lemma Codes.expand (a : Codes g p e A x) (h : e≤d) (m : ℕ) :
    Codes g p d (A.prod ((Load.num m).prod (pad g (d-e)))) (x*(m*den p (d-e))) := by
  have hv := a.mul ((Codes.num g p m).mul (code_pad g p (d-e)))
  rwa [zero_add,add_tsub_cancel_of_le h] at hv

end PL01.Family.BoxProof
