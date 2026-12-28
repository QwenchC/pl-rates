import Papers.BoxPadding
namespace PL01.Family.BoxProof

structure Cell where
  d : Idx
  q : ℕ
  lo : Load
  hi : Load

def Holds (g : Radix) (p : Point) (C : Cell) (x : ℝ) :=
  0<C.q ∧ ∃ l r,Codes g p C.d C.lo l ∧ Codes g p C.d C.hi r ∧ r-l=C.q*den p C.d*x

def Cell.scale (g : Radix) (C : Cell) (d : Idx) (m : ℕ) :=
  let L := (Load.num m).prod (pad g (d-C.d))
  Cell.mk d (C.q*m) (C.lo.prod L) (C.hi.prod L)

def Cell.add (g : Radix) (C D : Cell) : Cell :=
  let t := C.d⊔D.d
  let q := Nat.lcm C.q D.q
  let a := C.scale g t (q/C.q)
  let b := D.scale g t (q/D.q)
  ⟨t,q,a.lo.join b.lo,a.hi.join b.hi⟩

def Cell.mul (C D : Cell) : Cell :=
  ⟨C.d+D.d,C.q*D.q,(C.lo.prod D.hi).join (C.hi.prod D.lo),
    (C.lo.prod D.lo).join (C.hi.prod D.hi)⟩
def Cell.neg (C : Cell) : Cell := ⟨C.d,C.q,C.hi,C.lo⟩
def Cell.ratio (n d : ℕ) := Cell.mk 0 (d+1) (Load.num 0) (Load.num n)
def Cell.axis (g : Radix) (d : Idx) := Cell.mk d 1 (Load.num 0) (Load.var g d)

variable {g : Radix} {e f d : Idx} {p : Point} {L M : List Idx}
variable {A B : Load} {x y : ℝ}
variable {C D : Cell}

lemma den_mul (p : Point) (e f : Idx) : den p (e+f)=den p e*den p f := mon_mul (1+p) e f

namespace Holds
lemma scale (a : Holds g p C x) (h : C.d≤d) {m : ℕ} (hm : 0 < m) :
    Holds g p (C.scale g d m) x := by
  obtain ⟨hq,l,r,hl,hr,hv⟩ := a
  refine ⟨mul_pos hq hm,_,_,hl.expand h m,hr.expand h m,?_⟩
  have he := den_mul p C.d (d-C.d)
  rw [add_tsub_cancel_of_le h] at he
  simp only [Cell.scale,Nat.cast_mul,he,← sub_mul,hv]
  ring

lemma add (a : Holds g p C x) (b : Holds g p D y) :
    Holds g p (Cell.add g C D) (x+y) := by
  have hab := Nat.lcm_pos a.1 b.1
  have hqa := Nat.mul_div_cancel' (Nat.dvd_lcm_left C.q D.q)
  have hqb := Nat.mul_div_cancel' (Nat.dvd_lcm_right C.q D.q)
  have ha := Nat.pos_of_mul_pos_left (hqa.symm ▸ hab)
  have hb := Nat.pos_of_mul_pos_left (hqb.symm ▸ hab)
  obtain ⟨_,l,r,hl,hr,h1⟩ := a.scale (le_sup_left (b:=D.d)) ha
  obtain ⟨_,u,v,hu,hv,h2⟩ := b.scale (le_sup_right (a:=C.d)) hb
  refine ⟨hab,_,_,hl.add hu,hr.add hv,?_⟩
  simp only [Cell.add,Cell.scale,hqa,hqb] at h1 h2 ⊢
  linarith only [h1,h2]

lemma mul (a : Holds g p C x) (b : Holds g p D y) : Holds g p (C.mul D) (x*y) := by
  obtain ⟨h1,l,r,hl,hr,hx⟩ := a
  obtain ⟨h2,u,v,hu,hv,hy⟩ := b
  refine ⟨mul_pos h1 h2,_,_,(hl.mul hv).add (hr.mul hu),(hl.mul hu).add (hr.mul hv),?_⟩
  simp only [Cell.mul,Nat.cast_mul,den_mul]
  linarith only [congrArg₂ (· * ·) hx hy]

lemma neg (a : Holds g p C x) : Holds g p C.neg (-x) := by
  obtain ⟨h1,l,r,hl,hr,hx⟩ := a
  exact ⟨h1,r,l,hr,hl,by simp [Cell.neg,← hx]⟩

lemma ratio (g : Radix) (p : Point) (n d : ℕ) :
    Holds g p (Cell.ratio n d) ((n:ℝ)/(d+1)) := by
  refine ⟨Nat.succ_pos _,_,_,Codes.num g p 0,Codes.num g p n,?_⟩
  simp [Cell.ratio,den,mon]
  field_simp

lemma axis (g : Radix) (p : Point) (d : Idx) (hp : 0≤p) :
    Holds g p (Cell.axis g d) (mon p d/den p d) := by
  have hd : (0:Idx)≤d := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨one_pos,_,_,(Codes.num g p 0).weaken hd,Codes.atom g p d,?_⟩
  simp [Cell.axis,mul_div_cancel₀ _ (den_pos hp d).ne']

end Holds

end PL01.Family.BoxProof
