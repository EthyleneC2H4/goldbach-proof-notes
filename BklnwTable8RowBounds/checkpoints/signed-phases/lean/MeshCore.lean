import Init
/- Evaluating a finite trigonometric sum without floating-point operations.
All arithmetic certificates below are checked by kernel reduction.
OpenAI GPT-6 and Codex. -/
namespace G018Mesh

def scale : Int := 2^120
def base : Int := 2^32
abbrev Pt := Int × Int

def times (z w : Pt) : Pt :=
  ((z.1*w.1-z.2*w.2)/scale, (z.1*w.2+z.2*w.1)/scale)

def rat (z : Pt) (a b : Int) : Pt :=
  (z.1*a/b, z.2*a/b)

def strictI {α : Type} (x : Int) (f : Int → α) : α :=
  match x with | .ofNat a => f (Int.ofNat a) | .negSucc a => f (Int.negSucc a)

def strictP {α : Type} (z : Pt) (f : Pt → α) : α :=
  strictI z.1 fun a => strictI z.2 fun b => f (a,b)

def squareSteps (z : Pt) : Nat → Pt :=
  Nat.rec z (fun _ v => strictP v fun w => times w w)

def phase (u v : Int) : Pt :=
  squareSteps (scale, (scale*u)/(v*2^60)) 60

def start (k a : Int) := rat (phase (k*a) (base*1000)) (2*base) k

def delta (k h m : Int) := phase (k*h) (base*1000*m)

def trace (r : Pt) (z : Pt) : Nat → List Int
  | 0 => [z.2]
  | n+1 => z.2 :: (strictP (times z r) fun b => trace r b n)

def chunk (k a h : Int) (m : Nat) : List Int :=
  strictP (delta k h m) fun r => strictP (start k a) fun z => trace r z m

def addV : List Int → List Int → List Int
  | a::as', b::bs => strictI (a+b) fun c => c :: addV as' bs
  | _,_ => []

def pushRows (a h : Int) (m : Nat) : List Int → List Int → List Int
  | [], acc => acc
  | k::v,acc => addV (chunk k a h m) (pushRows a h m v acc)

def table (a h : Int) (m : Nat) (ks : List Int) :=
  pushRows a h m ks (List.replicate (m+1) 0)

def inside (limit : Int) (v : List Int) : Bool :=
  v.all (fun n => decide (-limit*scale ≤ 100*n ∧ 100*n ≤ limit*scale))

def check (a h : Int) (m : Nat) (limit : Int) (l : List Int) : Bool :=
  inside limit (table a h m l)

theorem push_append (a h : Int) (m : Nat) (ks ts acc : List Int) :
    pushRows a h m (ks++ts) acc = pushRows a h m ks (pushRows a h m ts acc) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append, pushRows, pushRows, ih]

structure Done (a h : Int) (m : Nat) (ks : List Int) where
  out : List Int
  passed : table a h m ks = out

def Done.empty (a h : Int) (m : Nat) : Done a h m [] := ⟨List.replicate (m+1) 0,rfl⟩

def Done.step {a h : Int} {m : Nat} {ts : List Int} (r : Done a h m ts)
    (ks out : List Int) (ok : (pushRows a h m ks r.out == out) = true) :
    Done a h m (ks++ts) := by
  refine ⟨out,?_⟩
  rw [table,push_append]
  change pushRows a h m ks (table a h m ts) = _
  rw [r.passed]
  exact eq_of_beq ok

theorem result {a h : Int} {m : Nat} {ks : List Int} (r : Done a h m ks)
    {c : Int} (he : inside c r.out = true) : check a h m c ks = true := by
  rw [check,r.passed,he]

-- Price paid by each pair, conservatively rounded down in units of 10^(-10).
def priceUnit : Int := 10000000000

def price (k : Int) :=
  2*(priceUnit*base/(k+1) - (priceUnit*base*base/(k*k)+1) - 40)

def priced : List Int → Int
  | [] => 0
  | k::xs => price k + priced xs

def curvature : List Int → Int
  | [] => 0
  | k::xs => k+1+curvature xs

def validKs : List Int → Int → Bool
  | [], _ => true
  | k::ks, u => decide (u < k ∧ 14*base ≤ k ∧ k+1 ≤ 1200*base) && validKs ks (k+1)

end G018Mesh
