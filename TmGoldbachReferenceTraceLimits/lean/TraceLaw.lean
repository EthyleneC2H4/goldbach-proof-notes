import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-!
Deterministic two-symbol trace lower bounds. The reference program
is dukedomlyx's 17-row blank tape construction at commit
18907f35d5d7f9b31c3ae4941987166c03a012dc. The use of matching
read prefixes to rule out equal states was discussed by cyanseek
in discussion 15484 and by zhupengshao-star in discussion 9250.
Independent certificate and formulation with OpenAI GPT-6 via Codex.
-/
namespace TraceProof

def packed : ℕ :=
  57882667122909586236457323161690738699054069053165122243760781649785965104942997989215006572327773909254135814674622435315910623486889480911010054831524886117296066568232695337402568090

def digit (i : ℕ) := (packed >>> (3*i)) % 8

def rd (i : ℕ) : Bool := decide (4 ≤ digit i)
def wr (i : ℕ) : Bool := decide (2 ≤ digit i % 4)
def rt (i : ℕ) : Bool := decide (digit i % 2 = 1)

def same (n i j : ℕ) : Bool :=
  decide (i<n) && decide (j<n) && (rd i == rd j)

def conflict (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d+1, i, j => same n i j &&
    ((wr i != wr j || rt i != rt j) || conflict n d (i+1) (j+1))

def apart (n : ℕ) (b : Bool) (i j : ℕ) : Bool :=
  if i = n+1 then decide (j<n) && (rd j == b)
  else if j = n+1 then decide (i<n) && (rd i == b)
  else conflict n 6 i j

structure Law (n k : ℕ) (b : Bool) where
  q : ℕ → Fin k
  step : ∀ i j, same n i j = true → q i = q j → q (i+1) = q (j+1)
  bad : ∀ i j, apart n b i j = true → q i ≠ q j

namespace Law
variable {n k i j : ℕ} {b : Bool} {m : Law n k b} {s : List ℕ}

structure Different (m : Law n k b) (s : List ℕ) : Prop where
  nodup : (s.map m.q).Nodup
  distinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → m.q i ≠ m.q j

def Outside (m : Law n k b) (i : ℕ) (s : List ℕ) :=
  ∀ j ∈ s, m.q i ≠ m.q j

theorem nil (m : Law n k b) : Different m [] := by constructor <;> simp
theorem base (m : Law n k b) (i : ℕ) : Outside m i [] := by simp [Outside]
theorem join (h : m.q i ≠ m.q j) (t : Outside m i s) : Outside m i (j::s) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|hs
  · exact h
  exact t a hs

theorem Different.add (d : Different m s) (h : Outside m i s) :
    Different m (i::s) := by
  constructor
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,d.nodup⟩
    intro hi
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hi
    exact h a ha he.symm
  intro j hj x hx hn
  rcases List.mem_cons.mp hj with rfl|hj' <;> rcases List.mem_cons.mp hx with rfl|hx'
  · contradiction
  · exact h x hx'
  · exact (h j hj').symm
  exact d.distinct _ hj' _ hx' hn

theorem Different.block (d : Different m s) (i j)
    (h : (s.contains i && s.contains j && (i != j)) = true) : m.q i ≠ m.q j := by
  simp at h
  exact d.distinct _ h.1.1 _ h.1.2 h.2

theorem Different.large (d : Different m s) (h : decide (k < s.length) = true) : False := by
  have hc := Finset.card_le_univ (s.map m.q).toFinset
  rw [List.toFinset_card_of_nodup d.nodup,List.length_map,Fintype.card_fin] at hc
  exact not_lt.mpr hc (of_decide_eq_true h)

end Law
end TraceProof
