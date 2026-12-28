import FiberVariance

/-!
A finite bilinear identity for any two weights and the exact reflection.
No asymptotic information, parity assumption or sign cancellation is
required for the residual equality.
Original proof and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}
variable {v₁ v₂ : ℕ → ℝ} {s t : Bool}

def total (f : ℕ → ℝ) (n q r : ℕ) := ∑ i ∈ cell n q r, f i
def avg (f : ℕ → ℝ) (n q k : ℕ) := total f n q (k%q) / ((cell n q (k%q)).card:ℝ)
def reflected (n : ℕ) (f g : ℕ → ℝ) := ∑ k ∈ range (n+1), f k*g (n-k)
def projected (n q : ℕ) (f g : ℕ → ℝ) := reflected n (avg f n q) (avg g n q)
def residue (n q : ℕ) (f g : ℕ → ℝ) :=
  reflected n (fun k => f k - avg f n q k) (fun k => g k - avg g n q k)
def adj (n q r : ℕ) := (n+q-r) % q

lemma members (hk : k ∈ cell n q r) : k ≤ n ∧ k % q = r :=
  ⟨Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1),(mem_filter.mp hk).2⟩

lemma fiberwise (hq : 0 < q) (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), f k) = ∑ r ∈ range q, ∑ k ∈ cell n q r, f k :=
  (sum_fiberwise_of_maps_to (g:=fun k => k%q) (t:=range q)
    (fun k _ => mem_range.mpr (Nat.mod_lt k hq)) f).symm

lemma reflected_symm (n : ℕ) (f g : ℕ → ℝ) : reflected n f g = reflected n g f := by
  unfold reflected
  rw [← sum_range_reflect (fun k => f k*g (n-k)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  rw [Nat.add_sub_cancel,show n-(n-i)=i by omega,mul_comm]

lemma adj_of (hk : k ∈ cell n q r) : (n-k) % q = adj n q r := by
  obtain ⟨hl,hr⟩ := members hk
  have hv : n ≡ n+q [MOD q] := by simp [Nat.ModEq]
  have ht : k ≡ r [MOD q] := by rw [← hr];simp [Nat.ModEq]
  have hr' : r ≤ k := by rw [← hr];exact Nat.mod_le _ _
  exact Nat.ModEq.sub hl (by omega : r ≤ n+q) hv ht

lemma average_const (f : ℕ → ℝ) (hk : k ∈ cell n q r) :
    avg f n q k = total f n q r / ((cell n q r).card:ℝ) := by
  unfold avg;rw [(members hk).2]

lemma reverse_const (f : ℕ → ℝ) (hk : k ∈ cell n q r) :
    avg f n q (n-k) = total f n q (adj n q r) / ((cell n q (adj n q r)).card:ℝ) := by
  unfold avg;rw [adj_of hk]

lemma total_avg (f : ℕ → ℝ) (n q r : ℕ) :
    ∑ k ∈ cell n q r, avg f n q k = total f n q r := by
  rcases (cell n q r).eq_empty_or_nonempty with h|h
  · simp [total,h]
  rw [sum_congr rfl (fun _ hk => average_const f hk),sum_const,nsmul_eq_mul]
  have hp : 0 < ((cell n q r).card:ℝ) := by exact_mod_cast card_pos.mpr h
  field_simp

lemma avg_left (hq : 0 < q) (n : ℕ) (f g : ℕ → ℝ) :
    reflected n f (avg g n q) = projected n q f g := by
  unfold projected reflected
  rw [fiberwise hq,fiberwise hq (fun k => avg f n q k * avg g n q (n-k))]
  refine sum_congr rfl fun r _ => ?_
  let c := total g n q (adj n q r) / ((cell n q (adj n q r)).card:ℝ)
  have ht (a : ℕ → ℝ) : (∑ k ∈ cell n q r, a k * avg g n q (n-k)) =
      (∑ k ∈ cell n q r,a k)*c := by
    rw [sum_mul]
    exact sum_congr rfl (fun k hk => congrArg (a k * ·) (reverse_const g hk))
  rw [ht,ht,total_avg]
  rfl

lemma avg_right (hq : 0 < q) (n : ℕ) (f g : ℕ → ℝ) :
    reflected n (avg f n q) g = projected n q f g := by
  rw [reflected_symm,avg_left hq]
  exact reflected_symm .. 

theorem bilinear (hq : 0 < q) (n : ℕ) (f g : ℕ → ℝ) :
    residue n q f g = reflected n f g - projected n q f g := by
  have hx : residue n q f g =
      (reflected n f g - reflected n f (avg g n q)) -
      (reflected n (avg f n q) g - projected n q f g) := by
    simp only [residue,projected,reflected,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [hx,avg_left hq,avg_right hq,sub_self,sub_zero]

def noPair (n : ℕ) := ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

def plain (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
def color (s : Bool) (k : ℕ) : ℝ :=
  if k.Prime ∧ decide (0 ≤ tau k) = s then Real.log k else 0
def sign (s : Bool) : ℝ := if s then 1 else -1

lemma color_support (s : Bool) : primeSupport (color s) := by
  intro p hp
  simp [color,hp]

lemma color_id (s : Bool) (k : ℕ) :
    2 * color s k = plain k + sign s * marked k := by
  cases s <;> by_cases hp : k.Prime <;> by_cases h : 0 ≤ tau k <;>
    simp [color,plain,marked,sign,hp,h] <;> ring

lemma color_avg (s : Bool) (n q k : ℕ) :
    2 * avg (color s) n q k = avg plain n q k + sign s * avg marked n q k := by
  unfold avg total
  rw [← mul_div_assoc,mul_sum,sum_congr rfl (fun i _ => color_id s i),
    sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

lemma missed (hf : primeSupport f) (hg : primeSupport g) (hm : noPair n) :
    reflected n f g = 0 := by
  apply sum_eq_zero
  intro i hi
  have hu := mem_range.mp hi
  by_cases hp : i.Prime
  · have hn : ¬(n-i).Prime := fun h => hm ⟨i,n-i,hp,h,by omega⟩
    rw [hg _ hn,mul_zero]
  rw [hf _ hp,zero_mul]

theorem sign_residual (hm : noPair n) (hq : 0 < q) (s t : Bool) :
    residue n q (color s) (color t) = -projected n q (color s) (color t) := by
  rw [bilinear hq,missed (color_support _) (color_support _) hm,zero_sub]

def localModel (q r : ℕ) : ℝ := if r.Coprime q then (q:ℝ) / q.totient else 0
def model (q k : ℕ) := localModel q (k % q)
def normSq (n : ℕ) (f : ℕ → ℝ) := ∑ k ∈ range (n+1), f k ^ 2
def centering (n q : ℕ) :=
  ∑ r ∈ range q, (total plain n q r - (cell n q r).card * localModel q r)^2 /
    ((cell n q r).card:ℝ)
def baseline (n q : ℕ) :=
  ∑ r ∈ range q, ((cell n q r).card:ℝ)*(localModel q r)^2
def combined (n q : ℕ) := centering n q + energy marked n q
def mismatch (s : Bool) (n q k : ℕ) :=
  2 * avg (color s) n q k - model q k

lemma normSq_nn (n : ℕ) (f : ℕ → ℝ) : 0 ≤ normSq n f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma model_sq (n : ℕ) (hq : 0 < q) : normSq n (model q) = baseline n q := by
  unfold normSq
  rw [fiberwise hq]
  apply sum_congr rfl
  intro r _
  have hh (k) (hk : k ∈ cell n q r) : model q k ^ 2 = localModel q r ^ 2 := by
    rw [model,(members hk).2]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

lemma avg_sq (f : ℕ → ℝ) (n : ℕ) (hq : 0 < q) :
    normSq n (avg f n q) = energy f n q := by
  unfold normSq
  rw [fiberwise hq]
  apply sum_congr rfl
  intro r _
  have hh (k) (hk : k ∈ cell n q r) : avg f n q k ^ 2 =
      (total f n q r / ((cell n q r).card:ℝ))^2 := by rw [average_const f hk]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  change _ = (total f n q r)^2 / _
  by_cases hz : ((cell n q r).card:ℝ)=0
  · simp [hz]
  field_simp

lemma centered_sq (n : ℕ) (hq : 0 < q) :
    normSq n (fun i => avg plain n q i - model q i) = centering n q := by
  unfold normSq
  rw [fiberwise hq]
  apply sum_congr rfl
  intro r _
  have hh (k) (hk : k ∈ cell n q r) :
      (avg plain n q k - model q k)^2 =
      (total plain n q r / ((cell n q r).card:ℝ) - localModel q r)^2 := by
    rw [average_const plain hk,model,(members hk).2]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
  by_cases hz : ((cell n q r).card:ℝ)=0
  · simp [hz]
  field_simp

lemma mismatch_sq (s : Bool) (n : ℕ) (hq : 0 < q) :
    normSq n (mismatch s n q) ≤ 2 * combined n q := by
  rw [combined,← centered_sq n hq,← avg_sq marked n hq]
  unfold normSq
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mismatch,color_avg]
  have hh (u v t : ℝ) : (u+v-t)^2 ≤ 2*((u-t)^2+v^2) := by nlinarith [sq_nonneg (u-t-v)]
  refine (hh _ _ _).trans ?_
  cases s <;> simp [sign]

def unitCount (n q : ℕ) :=
  ((range q).filter (fun r => r.Coprime q ∧ (adj n q r).Coprime q)).card

def unitFloor :=
  ∀ n q : ℕ, Even n → 0 < q →
    (1:ℝ)/2 ≤ (q:ℝ) * unitCount n q / (q.totient:ℝ)^2

def unitControl (K : ℝ) :=
  ∀ n q : ℕ, 0 < q →
    baseline n q ≤ K*((n+1:ℕ):ℝ)*Real.log ((q+2:ℕ):ℝ)^2

lemma cell_floor (n : ℕ) (hr : r < q) : n/q ≤ (cell n q r).card := by
  rw [← card_range (n/q)]
  refine card_le_card_of_injOn (fun j => r+j*q) ?_ ?_
  · intro j hj
    have hu := mem_range.mp hj
    have hh := (Nat.mul_le_mul_right q hu).trans (Nat.div_mul_le_self n q)
    rw [Nat.succ_mul] at hh
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only;omega),by
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]⟩
  intro i _ j _ he
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q by omega)
  exact Nat.add_left_cancel he

lemma model_product (hq : 0 < q) (n : ℕ) :
    reflected n (model q) (model q) =
      ∑ r ∈ range q, ((cell n q r).card:ℝ) * (localModel q r * localModel q (adj n q r)) := by
  unfold reflected
  rw [fiberwise hq]
  apply sum_congr rfl
  intro r _
  have hh (k) (hk : k ∈ cell n q r) :
      model q k * model q (n-k) = localModel q r * localModel q (adj n q r) := by
    rw [model,model,(members hk).2,adj_of hk]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

lemma model_floor (hu : unitFloor) (he : Even n) (hq : 0 < q) (hn : 4*q ≤ n) :
    3*(n:ℝ)/8 ≤ reflected n (model q) (model q) := by
  let R := (range q).filter (fun r => r.Coprime q ∧ (adj n q r).Coprime q)
  have hr : 3*(n:ℝ)/8 ≤ ((n/q:ℕ):ℝ) * (q:ℝ) * ((1:ℝ)/2) := by
    have hh := Nat.mod_lt n hq
    have hz := Nat.mod_add_div n q
    rw [mul_comm q] at hz
    have ht : 3*n ≤ 4*(n/q*q) := by omega
    have hx : 3*(n:ℝ) ≤ 4*(((n/q:ℕ):ℝ)*q) := by exact_mod_cast ht
    linarith
  rw [model_product hq]
  calc
    _ ≤ _ := hr
    _ ≤ ((n/q:ℕ):ℝ) * (q:ℝ) * ((q:ℝ) * unitCount n q / (q.totient:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hu n q he hq) (by positivity)
    _ = ∑ _r ∈ R, ((n/q:ℕ):ℝ)*((q:ℝ)/q.totient)^2 := by
      rw [sum_const,nsmul_eq_mul]
      unfold unitCount
      unfold R
      ring
    _ ≤ ∑ r ∈ R, ((cell n q r).card:ℝ) * (localModel q r * localModel q (adj n q r)) := by
      apply sum_le_sum
      intro r h
      obtain ⟨hi,ha,hb⟩ := mem_filter.mp h
      change r.Coprime q at ha
      change (adj n q r).Coprime q at hb
      have hh := cell_floor n (mem_range.mp hi)
      have hz (i) (h : Nat.Coprime i q) : localModel q i = (q:ℝ)/q.totient := by
        unfold localModel
        split
        · rfl
        contradiction
      rw [hz r ha,hz _ hb,← sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (sq_nonneg ((q:ℝ)/q.totient))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro r _ _
      have h₀ (i : ℕ) : 0 ≤ localModel q i := by
        unfold localModel;split <;> positivity
      exact mul_nonneg (by positivity) (mul_nonneg (h₀ _) (h₀ _))

variable {K r₀ : ℝ}

lemma scalar_minor (x y a b : ℝ) (hr : 1 ≤ r₀) :
    a*b ≤ 4*x*y + 2*r₀*((2*x-a)^2+(2*y-b)^2) + (1/(4*r₀))*(a^2+b^2) := by
  have hp : 0 < r₀ := by linarith
  have hu (u v : ℝ) : -(u*v) ≤ r₀*u^2 + (1/(4*r₀))*v^2 := by
    field_simp
    nlinarith [sq_nonneg (2*r₀*u+v)]
  have hv (u v : ℝ) : -(u*v) ≤ r₀*(u^2+v^2) := by
    apply le_trans (b:=u^2+v^2)
    · nlinarith [sq_nonneg (u+v)]
    exact le_mul_of_one_le_left (by positivity) hr
  linarith only [hu (2*x-a) b,hu (2*y-b) a,hv (2*x-a) (2*y-b)]

lemma flip_sq (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+1), f (n-k)^2 = normSq n f := by
  simpa only [normSq,Nat.add_sub_cancel] using sum_range_reflect (fun i => f i ^2) (n+1)

lemma combined_nonneg (n q : ℕ) : 0 ≤ combined n q :=
  add_nonneg (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

lemma four_cells (n : ℕ) (hq : 0 < q) (s t : Bool) (hr : 1 ≤ r₀) :
    reflected n (model q) (model q) ≤
      4*projected n q (color s) (color t) + 8*r₀*combined n q +
        1/(2*r₀)*baseline n q := by
  let a := avg (color s) n q
  let b := avg (color t) n q
  have he (k : ℕ) : model q k * model q (n-k) ≤ 4*(a k*b (n-k)) +
      2*r₀*(mismatch s n q k ^ 2 + mismatch t n q (n-k)^2) +
      1/(4*r₀)*(model q k ^2 + model q (n-k)^2) := by
    rw [← mul_assoc 4]
    exact scalar_minor _ _ _ _ hr
  have hg := sum_le_sum (s:=range (n+1)) (fun i _ => he i)
  simp only [sum_add_distrib,← mul_sum] at hg
  rw [flip_sq n (mismatch t n q),flip_sq n (model q)] at hg
  refine hg.trans ?_
  change 4*projected n q (color s) (color t) +
    2*r₀*(normSq n (mismatch s n q)+normSq n (mismatch t n q)) +
    1/(4*r₀)*(normSq n (model q)+normSq n (model q)) ≤ _
  rw [model_sq n hq]
  apply add_le_add
  · apply add_le_add le_rfl
    have ht := mul_le_mul_of_nonneg_left (add_le_add (mismatch_sq s n hq)
      (mismatch_sq t n hq)) (by linarith : 0 ≤ 2*r₀)
    linarith only [ht]
  have : 0 < r₀ := by linarith
  field_simp
  exact le_of_eq (by ring)

def ok (n q : ℕ) := ∀ s t : Bool, (n:ℝ)/16 < projected n q (color s) (color t) ∧
  (noPair n → residue n q (color s) (color t) = -projected n q (color s) (color t))

def bad (n : ℕ) := (Ioc (block n) (2*block n)).filter (fun q => ¬ok n q)

lemma inside (hn : 4 ≤ n) (h : q ∈ Ioc (block n) (2*block n)) :
    0 < q ∧ 4*q ≤ n ∧ q+2 ≤ n := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  have he : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have hp : 8 ≤ Nat.log 2 n^8 :=
    le_trans (by decide : 8 ≤ 2^8) (Nat.pow_le_pow_left he _)
  have ht := (Nat.mul_le_mul_left (block n) hp).trans
    (Nat.div_mul_le_self n (Nat.log 2 n^8))
  omega

lemma baseline_small (hn : 4 ≤ n) (hq : 0 < q) (hu : q+2 ≤ n)
    (hc : unitControl K) (hk : 0 < K) (hl : 1 ≤ Real.log n) :
    1 / (2 * (64*(K+1)*Real.log n ^ 2)) * baseline n q ≤ (n:ℝ)/64 := by
  have hv : Real.log ((q+2 : ℕ):ℝ) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hu)
  have hh : ((n+1:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have hg : baseline n q ≤ (K+1) * (2*n) * Real.log n^2 := by
    apply (hc n q hq).trans
    exact mul_le_mul (mul_le_mul (by linarith) hh (by positivity) (by positivity))
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hv _) (sq_nonneg _) (by positivity)
  have hx : 0 < Real.log n := by linarith
  refine (mul_le_mul_of_nonneg_left hg
    (by positivity : (0:ℝ) ≤ 1 / (2*(64*(K+1)*Real.log n^2)))).trans (le_of_eq ?_)
  field_simp

theorem one_failure (hf : unitFloor) (hc : unitControl K) (hk : 0 < K)
    (hn : 4 ≤ n) (he : Even n) (hl : 1 ≤ Real.log n) (hh : q ∈ bad n) :
    (n:ℝ) ≤ 8192*(K+1)*(Real.log n)^2*combined n q := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hh
  obtain ⟨hq,hv,hx⟩ := inside hn ha
  have hu := model_floor hf he hq hv
  have ht := baseline_small hn hq hx hc hk hl
  have hs : ∃ s t, projected n q (color s) (color t) ≤ (n:ℝ)/16 := by
    by_contra! hw
    exact hb (fun s t => ⟨hw s t,fun h => sign_residual h hq s t⟩)
  obtain ⟨s,t,hg⟩ := hs
  have hh' : (1:ℝ) ≤ 64*(K+1)*Real.log n^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)
  have hm := four_cells n hq s t hh'
  linarith only [hu,ht,hm,hg,show (0:ℝ) ≤ n by positivity]
#print axioms G018Fiber.bilinear
#print axioms G018Fiber.sign_residual
#print axioms G018Fiber.mismatch_sq
#print axioms G018Fiber.model_floor
#print axioms G018Fiber.four_cells
#print axioms G018Fiber.one_failure

end
end G018Fiber

/-!
The signed variance suffices for every ordered pair of signs, with
an exceptional count of order Q / log² n. Three standard unsigned
inputs are discharged by verified upstream modules in the direct entry.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/
namespace G018Fiber
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n p q k r d u v i j l m h Q L H X : ℕ} {w f g B : ℕ → ℝ} {b C : ℝ}
variable {S T : Finset ℕ}
variable {K C₀ C₁ : ℝ}

def unsignedControl (C : ℝ) (n : ℕ) :=
  ∑ q ∈ Ioc (block n) (2*block n), centering n q ≤ C*n*block n / Real.log n^5
def signedControl (C : ℝ) (n : ℕ) :=
  ∑ q ∈ Ioc (block n) (2*block n), energy marked n q ≤ C*n*block n / Real.log n^4

lemma combined_control (h₀ : 0 ≤ C₀) (hc : unsignedControl C₀ n)
    (hs : signedControl C₁ n) (hl : 1 ≤ Real.log n) :
    ∑ q ∈ Ioc (block n) (2*block n), combined n q ≤
      (C₀+C₁)*n*block n / Real.log n^4 := by
  unfold combined
  rw [sum_add_distrib,add_mul,add_mul,add_div]
  apply add_le_add (hc.trans ?_) hs
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (by linarith) _) (pow_le_pow_right₀ hl (by decide))

theorem residual_count (hu : unitFloor) (hk : 0 < K) (hs : unitControl K)
    (hn : 4 ≤ n) (he : Even n) (hl : 1 ≤ Real.log n) (h₀ : 0 ≤ C₀)
    (hc : unsignedControl C₀ n) (hv : signedControl C₁ n) :
    ((bad n).card:ℝ) * Real.log n^2 ≤
      8192*(K+1)*(C₀+C₁)*block n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp' : 0 < Real.log n := by linarith
  let c := 8192*(K+1)*(Real.log n)^2
  have hc' : 0 ≤ c := by unfold c;positivity
  have hj (q) (hq : q ∈ bad n) : (n:ℝ) ≤ c*combined n q := one_failure hu hs hk hn he hl hq
  have hb := sum_le_sum hj
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hb
  have hg := (sum_le_sum_of_subset_of_nonneg
    (show bad n ⊆ Ioc (block n) (2*block n) from filter_subset ..)
    (fun q _ _ => combined_nonneg n q)).trans (combined_control h₀ hc hv hl)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((bad n).card:ℝ)*n*Real.log n^2 := by ring
    _ ≤ c*((C₀+C₁)*n*block n / Real.log n^4)*Real.log n^2 :=
      mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hg hc')) (sq_nonneg _)
    _ = _ := by unfold c;field_simp

def residualRate :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
    ((bad n).card:ℝ) * Real.log n^2 ≤ c*block n

def unsignedRate :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, unsignedControl C n

lemma log_after (C : ℝ) : ∃ N : ℕ, ∀ n ≥ N, C < Real.log n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp C)
  refine ⟨N,fun n hn => ?_⟩
  have ht := hN.trans_le (Nat.cast_le.mpr hn)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos C).trans ht)).mpr ht

theorem residual_rate (hu : unitFloor) (hc : ∃ K, 0 < K ∧ unitControl K)
    (hs : unsignedRate) (hv : varianceGoal) : residualRate := by
  obtain ⟨K,hk,hh⟩ := hc
  obtain ⟨C₀,h₀,N₀,hN⟩ := hs
  obtain ⟨C₁,h₁,N₁,hn₁,hv⟩ := hv
  obtain ⟨N₂,hn₂⟩ := log_after 1
  refine ⟨8192*(K+1)*(C₀+C₁),by positivity,max N₀ (max N₁ N₂),?_⟩
  intro n hn he
  exact residual_count hu hk hh (by omega) he (hn₂ _ (by omega)).le h₀.le
    (hN _ (by omega)) (hv n (by omega) he)

lemma rate_to_count (hr : residualRate) :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      ((bad n).card:ℝ) ≤ (block n:ℝ) / Real.log (Real.log n) := by
  obtain ⟨c,hc,N,hN⟩ := hr
  obtain ⟨T,hT⟩ := log_after (max 1 c)
  refine ⟨max N T,?_⟩
  intro n hn he
  have hl := hT n (by omega)
  have hu := (le_max_left ..).trans_lt hl
  have hp : 0 < Real.log n := by linarith
  have hx := (le_max_right ..).trans_lt hl
  have ha := hN n (by omega) he
  rw [le_div_iff₀ (Real.log_pos hu)]
  apply le_of_mul_le_mul_right _ hc
  have ht : Real.log (Real.log n) ≤ Real.log n := by
    linarith [Real.log_le_sub_one_of_pos hp]
  calc
    _ = ((bad n).card:ℝ) * (Real.log (Real.log n)*c) := by ring
    _ ≤ ((bad n).card:ℝ) * Real.log n^2 :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul ht hx.le hc.le hp.le).trans (le_of_eq (sq _).symm)) (by positivity)
    _ ≤ _ := ha.trans (le_of_eq (mul_comm ..))


def residualGoal : Prop := (by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let w := fun (s : Bool) (p : ℕ) =>
      if p.Prime ∧ decide (0 ≤ tau p) = s then Real.log p else 0
    let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k%q=r)
    let avg := fun (s : Bool) (n q k : ℕ) =>
      let D := F n q (k%q)
      (∑ i ∈ D, w s i)/(D.card:ℝ)
    let G := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), avg s n q k * avg t n q (n-k)
    let E := fun (s t : Bool) (n q : ℕ) =>
      ∑ k ∈ Finset.range (n+1), (w s k - avg s n q k) * (w t (n-k) - avg t n q (n-k))
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) →
      ∀ q : ℕ, 0 < q → ∀ s t : Bool, E s t n q = -(G s t n q)) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      let Q := n/(Nat.log 2 n)^8
      let ok := fun q : ℕ => ∀ s t : Bool, (n:ℝ)/16 < G s t n q ∧
        ((¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=n) → E s t n q = -(G s t n q))
      (((Finset.Ioc Q (2*Q)).filter (fun q => ¬ ok q)).card : ℝ) ≤ (Q:ℝ)/Real.log (Real.log n))

theorem exact_missed_and_rate (hr : residualRate) : residualGoal := by
  refine ⟨?_,?_⟩
  · intro n _ _ hm q hq s t
    exact sign_residual hm hq s t
  obtain ⟨N,hN⟩ := rate_to_count hr
  refine ⟨N,?_⟩
  intro n hn he
  refine le_trans ?_ (hN n hn he)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hu,hb⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hu,fun hz => hb (fun s t => hz s t)⟩

def floorSource : Prop :=
  (let R := fun n q : ℕ =>
      ((Finset.range q).filter (fun r => r.Coprime q ∧ ((n + q - r) % q).Coprime q)).card
    ∀ n q : ℕ, Even n → 0 < q → (1 : ℝ) / 2 ≤ (q : ℝ) * (R n q : ℝ) / (q.totient : ℝ) ^ 2)

def upperSource : Prop :=
  (let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k % q=r); let μ := fun q r : ℕ => if r.Coprime q then (q:ℝ)/(q.totient:ℝ) else 0; let U := fun n q => ∑ r ∈ Finset.range q, ((F n q r).card:ℝ)*(μ q r)^2; ∃ C : ℝ, 0<C ∧ ∀ n q : ℕ, 0<q → U n q ≤ C*((n+1:ℕ):ℝ)*(Real.log ((q+2:ℕ):ℝ))^2)

def centerSource : Prop :=
  (let F := fun n q r : ℕ => (Finset.range (n+1)).filter (fun k => k %q=r); let w := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0; let A := fun n q r : ℕ => ∑ k ∈ F n q r, w k; let μ := fun q r : ℕ => if r.Coprime q then (q:ℝ)/(q.totient:ℝ) else 0; let v := fun n q r : ℕ => A n q r-((F n q r).card:ℝ)*μ q r; let E := fun n q => ∑ r ∈ Finset.range q, (v n q r)^2/((F n q r).card:ℝ); let Q := fun n : ℕ => n/(Nat.log 2 n)^8; ∃ C : ℝ, 0<C ∧ ∃ X : ℕ, ∀ n≥X, (∑ q ∈ Finset.Ioc (Q n) (2*Q n), E n q) ≤ C*(n:ℝ)*(Q n:ℝ)/(Real.log (n:ℝ))^5)

theorem transfer_rate (hf : floorSource) (hu : upperSource) (hc : centerSource)
    (hs : varianceGoal) : residualRate :=
  residual_rate hf hu hc hs

theorem from_variance (hf : floorSource) (hu : upperSource) (hc : centerSource)
    (hs : varianceGoal) : residualGoal :=
  exact_missed_and_rate (transfer_rate hf hu hc hs)

theorem from_prefixes (hf : floorSource) (hu : upperSource) (hc : centerSource)
    (hp : smallInput) : longGoal ∧ varianceGoal ∧ residualRate ∧ residualGoal := by
  have hv := variance_of_small hp
  have hr := transfer_rate hf hu hc hv
  exact ⟨long_of_small hp,hv,hr,exact_missed_and_rate hr⟩

#print axioms G018Fiber.combined_control
#print axioms G018Fiber.residual_count
#print axioms G018Fiber.residual_rate
#print axioms G018Fiber.rate_to_count
#print axioms G018Fiber.exact_missed_and_rate
#print axioms G018Fiber.transfer_rate
#print axioms G018Fiber.from_variance
#print axioms G018Fiber.from_prefixes

end
end G018Fiber
