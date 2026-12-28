import Papers.BoxArithmetic
namespace PL01.Family.BoxProof

noncomputable section

def pull (x : ℝ) := x/(1+x)
def pulls (p : Point) : Point := (pull p.1,pull p.2.1,pull p.2.2)

structure Plot where
  compute : Radix → Cell
  val : Point → ℝ
  valid : ∀ g p, 0≤p → Holds g p (compute g) (val (pulls p))

namespace Plot
def frac (n d : ℕ) : Plot where
  compute _ := Cell.ratio n (d-1)
  val _ := (n:ℝ)/((d-1:ℕ)+1)
  valid g p _ := Holds.ratio g p _ _

def X : Plot where
  compute g := Cell.axis g unitX
  val p := p.1
  valid g p hp := by
    simpa [unitX,mon,den,pull,pulls] using Holds.axis g p unitX hp

def Y : Plot where
  compute g := Cell.axis g unitY
  val p := p.2.1
  valid g p hp := by
    simpa [unitY,mon,den,pull,pulls] using Holds.axis g p unitY hp

def Z : Plot where
  compute g := Cell.axis g unitZ
  val p := p.2.2
  valid g p hp := by
    simpa [unitZ,mon,den,pull,pulls] using Holds.axis g p unitZ hp

def sum (a b : Plot) : Plot where
  compute g := Cell.add g (a.compute g) (b.compute g)
  val p := a.val p+b.val p
  valid g p hp := (a.valid g p hp).add (b.valid g p hp)

def prod (a b : Plot) : Plot where
  compute g := (a.compute g).mul (b.compute g)
  val p := a.val p*b.val p
  valid g p hp := (a.valid g p hp).mul (b.valid g p hp)

def opp (a : Plot) : Plot where
  compute g := (a.compute g).neg
  val p := -a.val p
  valid g p hp := (a.valid g p hp).neg

def power (a : Plot) : ℕ → Plot
  | 0 => frac 1 1
  | n+1 => prod (power a n) a

instance : Add Plot := ⟨sum⟩
instance : Mul Plot := ⟨prod⟩
instance : Neg Plot := ⟨opp⟩
instance : Sub Plot := ⟨fun a b => sum a (opp b)⟩
instance : Pow Plot ℕ := ⟨power⟩
instance (n : ℕ) : OfNat Plot n := ⟨frac n 1⟩
lemma plus (a b : Plot) (p : Point) : (a+b).val p=a.val p+b.val p := rfl
lemma times (a b : Plot) (p : Point) : (a*b).val p=a.val p*b.val p := rfl
lemma minus (a b : Plot) (p : Point) : (a-b).val p=a.val p-b.val p := (sub_eq_add_neg _ _).symm
lemma neg (a : Plot) (p : Point) : (-a).val p= -a.val p := rfl
lemma pow (a : Plot) (p : Point) (n : ℕ) : (a^n).val p=a.val p^n := by
  change (power a n).val p=_
  induction n with
  | zero => simp [power,frac]
  | succ n ih => rw [power,prod,pow_succ];simp only [ih]
lemma numeral (n : ℕ) (p : Point) : (ofNat(n) : Plot).val p=(n:ℝ) := by
  change (frac n 1).val p=_
  simp [frac]
lemma fraction (n d : ℕ) (hd : d ≠ 0) (p : Point) : (frac n d).val p=(n:ℝ)/(d:ℝ) := by
  change (n:ℝ)/((d-1:ℕ)+1)=_
  rw [← Nat.cast_succ,show (d-1).succ=d by omega]
lemma xval (p : Point) : X.val p=p.1 := rfl
lemma yval (p : Point) : Y.val p=p.2.1 := rfl
lemma zval (p : Point) : Z.val p=p.2.2 := rfl

end Plot
end

end PL01.Family.BoxProof
