import CountCertificate
import Scan

/-! Exact extraction of all relevant Goldbach counts from the square
of a packed indicator of the odd primes. The coefficient at index i
counts ordered pairs summing to 2*i+2. Related context:
goldbach-proofs, PortPackedConvolution, 041bc2a6c002261e60c868f26ed6ad8826eee6fa.
Instead of bounding the sum of all coefficients, we use an injection of
each fibre into the allowed first coordinates. The checker uses only
truncated digits and complementary upper and lower bounds for the windows.
Developed with OpenAI GPT-6 and Codex. -/

namespace G018Packed
open Finset G018Transfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
variable {b i j k n m p r X M : ℕ}


lemma viaFactorial (hl : k < p) (hk : 2 ≤ k) (hu : p ≤ k^2) :
    p.gcd k.factorial = 1 ↔ p.Prime := by
  constructor
  · intro hg
    by_contra hn
    have hm := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have hv : p.minFac ≤ k := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hm.trans hu)
    have hp := Nat.minFac_prime (show p ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp.pos hv)
    exact hp.not_dvd_one (hg ▸ hd)
  intro hp
  exact Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr (fun d => hl.not_ge
    (hp.dvd_factorial.mp d)))

lemma mark_ok (h : p ≤ 262144) : mark p = true ↔ p.Prime := by
  rw [mark]
  split
  · simp
  split
  · rw [decide_eq_true_eq,show fm = Nat.factorial 64 by decide +kernel]
    exact viaFactorial (by omega) (by decide) (by omega)
  rw [decide_eq_true_eq,show fh = Nat.factorial 512 by decide +kernel]
  exact viaFactorial (by omega) (by decide) (by omega)

def pack (f : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, f i * rad^i

lemma shift (z i : ℕ) : z <<< (18*i) = z * rad^i := by
  rw [Nat.shiftLeft_eq, pow_mul];rfl

lemma tab_pack (k b : ℕ) : (tab b k).1 = pack (fun i => digit (b+i)) (2^k) := by
  induction k generalizing b with
  | zero => simp [tab,pack]
  | succ k ih =>
    rw [tab]
    dsimp only
    rw [shift,ih,ih,pack,pack,pack,pow_succ 2 k,mul_two,sum_range_add,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [add_assoc,pow_add];ring

lemma tab_start (M : ℕ) : (tab 0 M).1 = pack digit (2^M) := by
  rw [tab_pack];simp

lemma low_sum {f : ℕ → ℕ} (h : ∀ i < m, f i < rad) :
    pack f m < rad^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hs := Nat.mul_le_mul_right (rad^m) (show f m+1 ≤ rad from h m (by omega))
    rw [Nat.add_mul,one_mul] at hs
    unfold pack at *
    rw [sum_range_succ,pow_succ']
    omega

lemma chop (f : ℕ → ℕ) (h : k ≤ m) :
    pack f m = pack f k + rad^k * pack (fun i => f (k+i)) (m-k) := by
  unfold pack
  rw [show range m=range (k+(m-k)) by rw [Nat.add_sub_of_le h],sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add];ring

lemma lowDigit {f : ℕ → ℕ} (h : ∀ i < m, f i < rad) (hi : i < m) :
    pack f m / rad^i % rad = f i := by
  have hp : 0 < rad^i := pow_pos (by decide) _
  have hq := low_sum (f:=f) (m:=i) (fun j hj => h j (by omega))
  rw [chop f hi.le,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hq,zero_add]
  have ht : 1 ≤ m-i := by omega
  rw [chop _ ht,pow_one,Nat.add_mul_mod_self_left]
  simpa [pack] using Nat.mod_eq_of_lt (h i hi)

def U (m : ℕ) := (range m).filter fun i => (2*i+1).Prime

lemma pack_as_set (hm : m ≤ 131072) :
    pack digit m = ∑ i ∈ U m, rad^i := by
  rw [pack,U,sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [digit,mark_ok (show 2*i+1 ≤ 262144 by omega)]
  split <;> simp

lemma tab_count (hm : m ≤ 131072) :
    pack digit m % (rad-1) = (U m).card := by
  have hl : (U m).card < rad-1 := by
    apply lt_of_le_of_lt (card_filter_le ..)
    rw [card_range];unfold rad;omega
  have he : rad ≡ 1 [MOD rad-1] := by decide
  rw [pack_as_set hm]
  have ht : ∀ s : Finset ℕ, (∑ i ∈ s, rad^i) ≡ s.card [MOD rad-1] := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,card_empty]
    | @insert j s hn ih =>
      rw [sum_insert hn,card_insert_of_notMem hn,add_comm s.card]
      simpa only [one_pow] using (he.pow j).add ih
  exact (show (∑ i ∈ U m, rad^i) % (rad-1) = (U m).card % (rad-1) from ht _).trans
    (Nat.mod_eq_of_lt hl)

def boxes (m : ℕ) := U m ×ˢ U m
def fibre (m i : ℕ) := (boxes m).filter fun q => q.1+q.2=i

lemma squared (hm : m ≤ 131072) :
    pack digit m * pack digit m = pack (fun i => (fibre m i).card) (2*m) := by
  let f (q : ℕ × ℕ) := q.1+q.2
  have h (q : ℕ × ℕ) (hq : q ∈ boxes m) : f q ∈ range (2*m) := by
    simp only [boxes,U,mem_product,mem_filter,mem_range] at hq
    dsimp [f];rw [mem_range];omega
  rw [pack_as_set hm,sum_mul_sum]
  have ht : (∑ i ∈ U m, ∑ j ∈ U m, rad^i * rad^j) = ∑ q ∈ boxes m, rad^(f q) := by
    rw [boxes,sum_product]
    simp only [f,pow_add]
  rw [ht,← sum_fiberwise_of_maps_to h,pack]
  apply sum_congr rfl
  intro i hi
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro q hq
  rw [(mem_filter.mp hq).2]

lemma fibre_small (hm : m ≤ 131072) (i : ℕ) : (fibre m i).card < rad := by
  have hv : (fibre m i).card ≤ (U m).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      exact (mem_product.mp (mem_filter.mp hq).1).1
    intro p hp q hq he
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    exact Prod.ext he (by omega)
  have hs : (U m).card ≤ m := by simpa [U] using card_filter_le (range m) (fun i => (2*i+1).Prime)
  unfold rad
  omega

lemma odd_index (h : (2*i+1).Prime) : 3 ≤ 2*i+1 := by have := h.two_le;omega

lemma Podd (h : p ∈ P n) : 3 ≤ p ∧ p<n ∧ p.Prime ∧ 2*(p/2)+1=p := by
  obtain ⟨ht,hp⟩ := mem_filter.mp h
  rw [mem_Ico] at ht
  have := hp.eq_two_or_odd
  exact ⟨ht.1,ht.2,hp,by omega⟩

lemma P_card (m : ℕ) : (P (2*m)).card = (U m).card := by
  symm
  refine card_bij (fun i _ => 2*i+1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    rw [mem_range] at hr
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨odd_index hp,by omega⟩,hp⟩
  · intro i hi j hj he
    omega
  intro p hp
  obtain ⟨_,hl,hpr,h₀⟩ := Podd hp
  exact ⟨p/2,mem_filter.mpr ⟨mem_range.mpr (by omega),h₀.symm ▸ hpr⟩,h₀⟩

lemma fibre_card (hi : i < m) : (fibre m i).card = A (2*i+2) := by
  unfold A R
  refine card_bij (fun x _ => 2*x.1+1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hp,hh⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have p₁ := (mem_filter.mp h₁).2
    have p₂ := (mem_filter.mp h₂).2
    have he : 2*i+2-(2*x.1+1)=2*x.2+1 := by omega
    rw [pool,mem_filter,he]
    exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨odd_index p₁,by omega⟩,p₁⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨odd_index p₂,by omega⟩,p₂⟩⟩
  · intro x hx y hy he
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    exact Prod.ext (by omega) (by omega)
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  obtain ⟨hl,h₁,hpr,h₂⟩ := Podd hp
  obtain ⟨_,_,hqr,h₃⟩ := Podd hq
  refine ⟨(p/2,(2*i+2-p)/2),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · rw [U,mem_filter,mem_range,h₂]
    exact ⟨by omega,hpr⟩
  · rw [U,mem_filter,mem_range,h₃]
    exact ⟨by omega,hqr⟩
  · dsimp;omega
  · exact h₂

lemma decode (h : 2^M ≤ 131072) (hi : i < 2^M) :
    ((tab 0 M).1*(tab 0 M).1)/rad^i % rad = A (2*i+2) := by
  rw [tab_start,squared h,lowDigit (fun j _ => fibre_small h j) (by omega),fibre_card hi]
variable {y t u x j l : ℕ}

lemma initial_rad (y t : ℕ) : initial y t = y % rad^t := by
  rw [initial,shift,one_mul]

lemma value_rad (y i : ℕ) : value y i = y / rad^i % rad := by
  rw [value,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

lemma value_shift (y i j : ℕ) : value (y >>> (18*i)) j = value y (i+j) := by
  rw [value_rad,value_rad,Nat.shiftRight_eq_div_pow,pow_mul,Nat.div_div_eq_div_mul,pow_add]
  rfl

lemma value_initial (hi : i < t) : value (initial y t) i = value y i := by
  rw [value_rad,initial_rad,value_rad,show rad^t = rad^i*rad^(t-i) by
    rw [← pow_add,Nat.add_sub_of_le hi.le],Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

lemma value_clip (hi : i < t) : value (clip y b t) i = value y (b+i) := by
  rw [clip,value_initial hi,value_shift]

lemma initial_pack (hm : m ≤ k) :
    initial (pack digit k) m = pack digit m := by
  have hx : ∀ i < m, digit i < rad := by intro i _;unfold digit rad;split <;> decide
  rw [initial_rad,chop digit hm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (low_sum hx)]

lemma card_upper (hM : 2^M ≤ 131072) (hm : m ≤ 2^M) (hn : n ≤ 2*m) :
    (P n).card ≤ initial (tab 0 M).1 m % (rad-1) := by
  rw [tab_start,initial_pack hm,tab_count (hm.trans hM),← P_card]
  apply card_le_card
  intro i hi
  simp only [P,mem_filter,mem_Ico] at hi ⊢
  exact ⟨⟨hi.1.1,hi.1.2.trans_le hn⟩,hi.2⟩

lemma run_pass (h : run k u t x y = true) (hl : l < 2^t) :
    ∃ w : ℕ, pass k u (x+l) w = true ∧ ∀ j ≤ 6*k, value w j = value y (l+j) := by
  induction t generalizing x y l with
  | zero =>
    rw [pow_zero] at hl
    rw [show l=0 by omega]
    simpa only [Nat.add_zero,Nat.zero_add] using
      (show ∃ w, pass k u x w = true ∧ ∀ j ≤ 6*k, value w j = value y j from
        ⟨y,h,fun _ _ => rfl⟩)
  | succ t ih =>
    rw [run,Bool.and_eq_true] at h
    rw [pow_succ] at hl
    by_cases ha : l < 2^t
    · obtain ⟨w,hp,hw⟩ := ih h.1 ha
      refine ⟨w,hp,?_⟩
      intro j hj
      rw [hw j hj,value_initial (by omega)]
    · obtain ⟨w,hp,hw⟩ := ih h.2 (show l-2^t < 2^t by omega)
      rw [show x+2^t+(l-2^t)=x+l by omega] at hp
      refine ⟨w,hp,?_⟩
      intro j hj
      rw [hw j hj,value_shift,show 2^t+(l-2^t+j)=l+j by omega]

open G018RealRoots
def fits (n k y : ℕ) := ∀ i ≤ 2*k, peak y i = A (n-6*k+6*i)
def fracBound (n k i : ℕ) := R n (n-6*k+6*i)

lemma clip_fits (hM : 2^M ≤ 131072) (hk : 3*k ≤ x) (hl : l < 2^t)
    (hu : x+2^t+3*k ≤ 2^M) (hy : ∀ j ≤ 6*k, value y j =
      value (clip ((tab 0 M).1*(tab 0 M).1) (x-3*k) (2^t+6*k)) (l+j)) :
    fits (2*(x+l)+2) k y := by
  intro i hi
  have hv : 3*i ≤ 6*k := by omega
  rw [peak,hy _ hv,value_clip (by omega),value_rad,decode hM (by omega)]
  congr 1
  omega

lemma reachR (hf : fits n k y) (hn : 6*k ≤ n) (he : Even n) (hi : i ≤ 2*k) :
    floorAt y k i ≤ fracBound n k i ∧ fracBound n k i ≤ peak y i := by
  rw [floorAt,hf i hi,fracBound]
  refine ⟨?_,rep_le _ _⟩
  let m := n-6*k+6*i
  let z := 6*(i-k)
  have hr : m ≤ n+z := by unfold m z;omega
  let S := (Icc 1 z).filter Odd
  let T := (Ico n (n+z)).filter Odd
  have hz : z%2=0 := by unfold z;omega
  have hh : n%2=0 := Nat.even_iff.mp he
  have hlo : pool m m ⊆ pool n m ∪ (S ∪ T) := by
    intro p hp
    have ho := (Podd (mem_filter.mp hp).1).2.2.2
    simp only [pool,P,mem_filter,mem_Ico] at hp
    rw [mem_union]
    by_cases ht : p < n ∧ m-p < n
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,ht.1⟩,hp.1.2⟩,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨by omega,ht.2⟩,hp.2.2⟩⟩)
    right
    simp only [S,T,mem_union,mem_filter,Nat.odd_iff,mem_Icc,mem_Ico]
    omega
  have h₁ : S.card ≤ (range (z/2)).card := by
    apply card_le_card_of_injOn (fun x => x/2)
    · intro x hx
      simp only [Finset.mem_coe,S,mem_filter,Nat.odd_iff,mem_Icc] at hx
      rw [Finset.mem_coe,mem_range];dsimp;omega
    intro a ha b hb hab
    simp only [Finset.mem_coe,S,mem_filter,Nat.odd_iff,mem_Icc] at ha hb
    dsimp at hab;omega
  have h₂ : T.card ≤ (range (z/2)).card := by
    apply card_le_card_of_injOn (fun x => (x-n)/2)
    · intro x hx
      simp only [Finset.mem_coe,T,mem_filter,Nat.odd_iff,mem_Ico] at hx
      rw [Finset.mem_coe,mem_range];dsimp;omega
    intro a ha b hb hab
    simp only [Finset.mem_coe,T,mem_filter,Nat.odd_iff,mem_Ico] at ha hb
    dsimp at hab;omega
  rw [card_range] at h₁ h₂
  have hl : (pool m m).card ≤ (pool n m).card + z := by
    apply (card_le_card hlo).trans
    exact (card_union_le ..).trans (Nat.add_le_add_left ((card_union_le S T).trans (by omega)) _)
  change (pool m m).card-z ≤ (pool n m).card
  omega

lemma cost_bound (hf : fits n k y) (hn : 6*k ≤ n) (he : Even n) (hj : j ≤ k) :
    (∏ i ∈ Icc 1 j, twins n i) ≤ cost y k j := by
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    have hl := (reachR hf hn he (show k-(j+1) ≤ 2*k by omega)).2
    have hr := (reachR hf hn he (show k+(j+1) ≤ 2*k by omega)).2
    unfold fracBound at hl hr
    rw [show n-6*k+6*(k-(j+1))=n-6*(j+1) by omega] at hl
    rw [show n-6*k+6*(k+(j+1))=n+6*(j+1) by omega] at hr
    rw [prod_Icc_succ_top (by omega),cost,twins,mul_comm (R n (n+6*(j+1)))]
    exact Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul hl hr)

lemma roots_at (h : roots y k t=true) (hi : i ≤ t) : 0 < floorAt y k i := by
  induction t with
  | zero =>
    rw [show i=0 by omega]
    simpa only [roots,decide_eq_true_eq] using h
  | succ t ih =>
    rw [roots,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases hi.eq_or_lt with he|he
    · rw [he];exact h.1.2
    exact ih h.1.1 (by omega)

lemma ratios_at (h : roots y k t=true) (hi : i+2 ≤ t) :
    4*peak y i*peak y (i+2) < k*floorAt y k (i+1)^2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [roots,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with he|he
    · rw [show t=i+1 by omega,ite_eq_right (by omega),decide_eq_true_eq,Nat.add_sub_cancel] at h
      exact of_decide_eq_true h.2
    exact ih h.1.1 (by omega)

lemma roots_prove (hf : fits n k y) (hn : 6*k ≤ n) (he : Even n) (h : roots y k (2*k)=true) :
    G018Test.tight k (2*k) (fracBound n k) := by
  constructor
  · intro i hi
    exact (roots_at h hi).trans_le (reachR hf hn he hi).1
  intro i hi
  apply lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 (reachR hf hn he (show i ≤ 2*k by omega)).2)
    (reachR hf hn he hi).2)
  exact (ratios_at h hi).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (reachR hf hn he (show i+1≤2*k by omega)).1 2))

lemma pass_gives (hf : fits (2*x+2) k y) (hn : 6*k ≤ 2*x+2) (hw : width (2*x+2)=k)
    (hp : (P (2*x+2)).card ≤ u) (h : pass k u x y=true) : G018Test.testAt (2*x+2) := by
  have he : Even (2*x+2) := by rw [Nat.even_iff];omega
  have hq : peak y k = A (2*x+2) := by
    rw [hf k (by omega),Nat.sub_add_cancel hn]
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,hq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have ha : 0 < A (2*x+2) := by
    have ht := roots_at h5 (show k ≤ 2*k by omega)
    rw [floorAt,Nat.sub_self,mul_zero,Nat.sub_zero,hq] at ht
    exact ht
  have hc : prodH (2*x+2) ≤ cost y k k := by
    rw [prodH,hw]
    exact cost_bound hf hn he le_rfl
  have hr : G018Test.tight (width (2*x+2)) (2*width (2*x+2))
      (fun i => R (2*x+2) (sample (2*x+2) i)) := by
    unfold sample
    rw [hw]
    exact roots_prove hf hn he h5
  unfold G018Test.testAt
  refine ⟨ha,?_,?_,?_,?_,hr⟩
  · rw [hw]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _)).trans h1
  · rw [hw]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hp _))) h2
  · rwa [hw]
  rw [hw]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) h4

theorem verify_sound (hM : 2^M ≤ 131072) (hk : 3*k ≤ x) (hn : 0 < k)
    (hu : x + 2^t + 3*k ≤ 2^M) (h₁ : 2^(k-1) ≤ 2*x+2)
    (h₂ : 2*(x+2^t) < 2^k) (h : verify M t k x=true) :
    ∀ n : ℕ, 2*x+2 ≤ n → n ≤ 2*(x+2^t) → Even n → G018Test.testAt n := by
  intro n hl hi he
  have hj : width n = k := by
    have hw := Nat.le_log_of_pow_le (by decide : 1 < 2) (h₁.trans hl)
    have hm := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self _ (by omega : n≠0)).trans_lt (hi.trans_lt h₂))
    unfold width;omega
  rw [Nat.even_iff] at he
  let l := n/2-x-1
  have hx : 2*(x+l)+2=n := by dsimp [l];omega
  have hd : l < 2^t := by dsimp [l];omega
  let u := initial (tab 0 M).1 (x+2^t) % (rad-1)
  let y := clip ((tab 0 M).1*(tab 0 M).1) (x-3*k) (2^t+6*k)
  change run k u t x y = true at h
  obtain ⟨w,hw,hy⟩ := run_pass h hd
  have hf := clip_fits hM hk hd hu hy
  have hc : (P n).card ≤ u := card_upper hM (by omega) hi
  rw [← hx] at hj hc ⊢
  exact pass_gives hf (by omega) hj hc hw

def TrueOn (a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b → Even n → G018Test.testAt n

lemma join {a b c d : ℕ} (h : c ≤ b+2) (hb : Even b) (hl : TrueOn a b)
    (hr : TrueOn c d) : TrueOn a d := by
  intro n hx hy he
  by_cases hn : n ≤ b
  · exact hl n hx hn he
  · exact hr n (by rw [Nat.even_iff] at hb he;omega) hy he

theorem all_three {a b : ℕ} (ha : 0 < a) (ht : TrueOn a b) :
    ∀ n : ℕ, a ≤ n → n ≤ b → Even n →
      G018Transfer.good n ∧ G018Disc.OK n ∧ G018RealRoots.realTest n := by
  intro n hl hu he
  exact G018Test.sufficient (ha.trans_le hl) (ht n hl hu he)

end
end G018Packed

#print axioms G018Packed.mark_ok
#print axioms G018Packed.tab_start
#print axioms G018Packed.tab_count
#print axioms G018Packed.squared
#print axioms G018Packed.decode
#print axioms G018Packed.run_pass
#print axioms G018Packed.reachR
#print axioms G018Packed.pass_gives
#print axioms G018Packed.verify_sound
#print axioms G018Packed.all_three
