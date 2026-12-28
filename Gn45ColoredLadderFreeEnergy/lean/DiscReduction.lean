import JointRoutes

/-!
The very same set works for the even-set disc condition. The tail estimate
uses only the number of primes below n, and the first coefficient uses the
actual prime pairs. OpenAI GPT-6 with Codex.
-/
namespace G018Disc
open Finset G018Transfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n i : ℕ} {z : ℂ}

def rows (n i : ℕ) := (Finset.univ : Finset (Fin (2*i+2) → Fin n)).filter
    (fun f => (∀ j, (f j).val ∈ P n) ∧ (∑ j, (f j).val) = n)
def coeff (n i : ℕ) := (rows n i).card
def term (n i : ℕ) (z : ℂ) := (coeff n i : ℂ)*z^i/(Nat.factorial (2*i+2):ℂ)
def F (n : ℕ) (z : ℂ) := ∑ i ∈ range n, term n i z
def OK (n : ℕ) := ∀ z : ℂ, (n:ℝ)^2*‖z‖ ≤ width n → 2*‖F n z-F n 0‖ < ‖F n 0‖

lemma drop (n i : ℕ) : coeff n i ≤ (P n).card^(2*i+1) := by
  have h (f : ↥(rows n i)) := (mem_filter.mp f.2).2
  let g : ↥(rows n i) → (Fin (2*i+1) → ↥(P n)) := fun f j =>
    ⟨(f.1 j.succ).val,(h f).1 j.succ⟩
  have hi : Function.Injective g := by
    intro f w hf
    have ht : ∀ j : Fin (2*i+1), f.1 j.succ = w.1 j.succ :=
      fun j => Fin.ext (congrArg Subtype.val (congrFun hf j))
    have h₁ := (h f).2
    have h₂ := (h w).2
    rw [Fin.sum_univ_succ] at h₁ h₂
    simp only [ht] at h₁
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ ht j
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,coeff] using
    Fintype.card_le_of_injective g hi

lemma first_coef (n : ℕ) : A n ≤ coeff n 0 := by
  have h (p : ↥(pool n n)) : p.val ∈ P n ∧ n-p.val ∈ P n := mem_filter.mp p.property
  have hl (p : ℕ) (hp : p ∈ P n) : p < n := (mem_Ico.mp (mem_filter.mp hp).1).2
  let f (p : ↥(pool n n)) : Fin 2 → Fin n :=
    ![⟨p.1,hl _ (h p).1⟩,⟨n-p.1,hl _ (h p).2⟩]
  have hm (p : ↥(pool n n)) : f p ∈ rows n 0 := by
    rw [rows,mem_filter]
    refine ⟨mem_univ _,?_,?_⟩
    · intro j
      change Fin 2 at j
      fin_cases j
      · exact (h p).1
      · exact (h p).2
    change (∑ j : Fin 2, (f p j).val)=n
    rw [Fin.sum_univ_two]
    exact Nat.add_sub_of_le (hl _ (h p).1).le
  let g : ↥(pool n n) → ↥(rows n 0) := fun p => ⟨f p,hm p⟩
  have hg : Function.Injective g := fun x y he =>
    Subtype.ext (congrArg Fin.val (congrFun (congrArg Subtype.val he) 0))
  simpa only [Fintype.card_coe,coeff,A,R] using Fintype.card_le_of_injective g hg

lemma fact (j : ℕ) : 24*4^j ≤ Nat.factorial (2*(j+1)+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    let a := 2*(j+1)+2
    rw [show 2*(j+1+1)+2=a+1+1 by dsimp [a];omega, Nat.factorial_succ,Nat.factorial_succ,
      pow_succ 4,← mul_assoc,mul_comm _ 4,← mul_assoc (a+1+1)]
    exact Nat.mul_le_mul (by dsimp [a];nlinarith) ih

lemma term_bound (hz : ((P n).card:ℝ)^2*‖z‖ ≤ 1) (j : ℕ) :
    ‖term n (j+1) z‖ ≤ ((P n).card:ℝ)^3*‖z‖/24 * (1/4:ℝ)^j := by
  let u : ℝ := (P n).card
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hf : (24:ℝ)*4^j ≤ Nat.factorial (2*(j+1)+2) := by exact_mod_cast fact j
  have hh : (coeff n (j+1):ℝ) ≤ u^(2*(j+1)+1) := by unfold u;exact_mod_cast drop n (j+1)
  rw [term,norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast]
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hh (by positivity))
    (by positivity) hf).trans ?_
  have ht : (u^2*‖z‖)^j ≤ 1 := pow_le_one₀ (show 0 ≤ u^2*‖z‖ by positivity) hz
  calc
    _ = (u^2*‖z‖)^j * (u^3*‖z‖/24 * (1/4:ℝ)^j) := by
      rw [show 2*(j+1)+1=2*j+3 by omega,pow_add,pow_mul,pow_succ ‖z‖,mul_pow,div_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ht

lemma geom (m : ℕ) : (∑ j ∈ range m, (1/4:ℝ)^j) ≤ 4/3 := by
  linarith only [geom_sum_mul (1/4:ℝ) m,show 0 ≤ (1/4:ℝ)^m by positivity]

lemma at_zero (hn : 0 < n) : F n 0 = coeff n 0 / (2:ℂ) := by
  rw [F,sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · norm_num [term,Nat.factorial]
  intro i _ hi
  simp [term,zero_pow hi]

lemma disc_tail (hn : 0 < n) (hz : ((P n).card:ℝ)^2*‖z‖ ≤ 1) :
    ‖F n z-F n 0‖ ≤ ((P n).card:ℝ)^3*‖z‖/18 := by
  have he : F n z-F n 0 = ∑ j ∈ range (n-1), term n (j+1) z := by
    rw [at_zero hn,F,show range n=range (n-1+1) by rw [Nat.sub_add_cancel hn],sum_range_succ']
    have hc : term n 0 z = coeff n 0 / (2:ℂ) := by norm_num [term,Nat.factorial]
    rw [hc,add_sub_cancel_right]
  rw [he]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (s:=range (n-1)) (fun j _ => term_bound hz j)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom _) (by positivity)).trans ?_
  apply le_of_eq
  ring

lemma log_frame (hf : Frame n) :
    8 ≤ Real.log n ∧ (width n:ℝ) ≤ 8/5 * Real.log n := by
  have hn := hf.1
  have hk := bit_min hn
  have hl : (16:ℝ) ≤ (Nat.log 2 n:ℝ) := by
    exact_mod_cast (show 16 ≤ Nat.log 2 n by unfold width at hk;omega)
  have hh : (2:ℝ)^(Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hv := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hv
  have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))
  unfold width
  push_cast
  constructor <;> linarith only [hl,hv,ht]

lemma pcount (hf : Frame n) :
    ((P n).card:ℝ)*Real.log n ≤ 3/2*(n:ℝ) := by
  have hn : 0 < n := by have := hf.1;omega
  have hL := (log_frame hf).1
  have hp : P n ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hi,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hi).2.le,hq⟩
  have h₁ : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => Real.log_natCast_nonneg _)
  have h₂ : ∑ p ∈ P n, (if p ∈ Icc 1 ⌊cut n⌋₊ then Real.log n else 0) ≤ cut n * Real.log n := by
    rw [← sum_filter]
    have hs : (P n).filter (fun p => p ∈ Icc 1 ⌊cut n⌋₊) ⊆ Icc 1 ⌊cut n⌋₊ :=
      fun _ h => (mem_filter.mp h).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Real.log_natCast_nonneg n)) ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by unfold cut;positivity)) (Real.log_natCast_nonneg _)
  have h₃ : (∑ _p ∈ P n, 99/100*Real.log n) ≤
      ∑ p ∈ P n, (Real.log p + (if p ∈ Icc 1 ⌊cut n⌋₊ then Real.log n else 0)) := by
    apply sum_le_sum
    intro p h
    split
    · linarith only [hL,Real.log_natCast_nonneg p]
    next ho =>
      have hh : cut n < p := lt_of_not_ge (fun hu =>
        ho (mem_Icc.mpr ⟨(mem_filter.mp h).2.pos,Nat.le_floor hu⟩))
      have hx := Real.log_le_log (show 0 < cut n by unfold cut;positivity) hh.le
      rw [add_zero]
      rwa [cut,Real.log_rpow (by positivity)] at hx
  have h₄ := hf.2.2.2.2.1
  unfold L at h₄
  have h₅ : 0 ≤ cut n := by unfold cut;positivity
  have hl : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₃
  have hs : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hs h₅,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]

lemma norm_price (hf : Frame n) (hz : (n:ℝ)^2*‖z‖ ≤ width n) :
    ((P n).card:ℝ)^2*‖z‖ ≤ 1 ∧
    ((P n).card:ℝ)^3*‖z‖*Real.log n^2 ≤ 27/5*n := by
  have hp := pcount hf
  obtain ⟨hl,hk⟩ := log_frame hf
  let u := ((P n).card:ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  let l := Real.log n
  have h₀ : 0 < l := by unfold l;linarith only [hl]
  have h₁ : (u*l)^2*‖z‖ ≤ (3/2*n)^2*‖z‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (norm_nonneg _)
  have h₂ : u^2*‖z‖*l ≤ 18/5 := by
    apply le_of_mul_le_mul_right _ h₀
    unfold l at *
    linarith only [h₁,hz,hk]
  constructor
  · apply le_of_mul_le_mul_right _ h₀
    change u^2*‖z‖*l ≤ 1*l
    unfold l at *
    linarith only [hl,h₂]
  have h₃ := mul_le_mul hp h₂ (by positivity) (by positivity)
  unfold l u at h₃
  linarith only [h₃]

theorem from_count (hf : Frame n) (ha : 1.315*(n:ℝ) ≤ (A n:ℝ)*L n) : OK n := by
  intro z hz
  have hn : 0 < n := by have := hf.1;omega
  obtain ⟨hh,hu⟩ := norm_price hf hz
  have hl := (log_frame hf).1
  have hpos : 0 < Real.log n^2 := sq_pos_of_pos (by linarith)
  have hc : (A n:ℝ) ≤ coeff n 0 := Nat.cast_le.mpr (first_coef n)
  have h₁ := mul_le_mul_of_nonneg_right (disc_tail hn hh) hpos.le
  have h₂ := mul_le_mul_of_nonneg_right hc hpos.le
  have hx : ‖F n 0‖ = (coeff n 0:ℝ)/2 := by
    rw [at_zero hn,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  rw [hx]
  apply lt_of_mul_lt_mul_right _ hpos.le
  unfold L at ha
  linarith only [h₁,h₂,ha,hu,(Nat.cast_pos.mpr hn : (0:ℝ) < n)]

theorem off_set (hn : 65536 ≤ n) (he : Even n) (hd : ¬ G018Joint.danger n) : OK n := by
  have hf : Frame n := by
    by_contra h
    exact hd ⟨hn,he,Or.inl h⟩
  exact from_count hf (G018Joint.safe hn he hd).2.1

def radius (n : ℕ) := (width n:ℝ)/(n:ℝ)^2
def tail (n : ℕ) (r : ℝ) := ∑ j ∈ range (n-1),
    (coeff n (j+1):ℝ)*r^(j+1)/(Nat.factorial (2*(j+1)+2):ℝ)

lemma split (hn : 0 < n) (z : ℂ) :
    F n z-F n 0 = ∑ j ∈ range (n-1), term n (j+1) z := by
  rw [at_zero hn,F,show range n=range (n-1+1) by rw [Nat.sub_add_cancel hn],sum_range_succ']
  have hc : term n 0 z = coeff n 0 / (2:ℂ) := by norm_num [term,Nat.factorial]
  rw [hc,add_sub_cancel_right]

lemma dominates (hn : 0 < n) {r : ℝ} (h : ‖z‖ ≤ r) :
    ‖F n z - F n 0‖ ≤ tail n r := by
  rw [split hn]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [term,norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) h _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma boundary (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ‖F n r - F n 0‖ = tail n r := by
  have he : F n r - F n 0 = (tail n r:ℂ) := by
    rw [split hn,tail,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    simp only [term,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  have hh : 0 ≤ tail n r := by unfold tail;positivity
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]

theorem radial (hn : 0 < n) : OK n ↔ 4*tail n (radius n) < coeff n 0 := by
  have h₀ : ‖F n 0‖ = (coeff n 0:ℝ)/2 := by
    rw [at_zero hn,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  have hr : 0 ≤ radius n := by unfold radius;positivity
  constructor
  · intro h
    have hh := h (radius n) (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
      exact le_of_eq (mul_div_cancel₀ _ (by positivity : (n:ℝ)^2≠0)))
    rw [boundary hn hr,h₀] at hh
    linarith
  intro hh z hz
  have hu : ‖z‖ ≤ radius n := (le_div_iff₀' (by positivity : 0 < (n:ℝ)^2)).mpr hz
  rw [h₀]
  linarith only [dominates hn hu,hh]

lemma rep_required (hn : 0 < n) (h : OK n) : 0 < A n := by
  have hr := (radial hn).mp h
  have hv : 0 ≤ tail n (radius n) := by unfold tail radius;positivity
  have hh : 0 < coeff n 0 := Nat.cast_pos.mp (by linarith : (0:ℝ) < coeff n 0)
  obtain ⟨f,hf⟩ := card_pos.mp hh
  obtain ⟨_,hp,he⟩ := mem_filter.mp hf
  change (∑ j : Fin 2, (f j).val) = n at he
  rw [Fin.sum_univ_two] at he
  have hx : n-(f 0).val=(f 1).val := by omega
  exact card_pos.mpr ⟨(f 0).val,mem_filter.mpr ⟨hp 0,by rw [hx];exact hp 1⟩⟩

def finiteTest (n : ℕ) : Prop :=
    4 * (∑ j ∈ range (n-1),
      (coeff n (j+1):ℚ)*((width n:ℚ)/(n:ℚ)^2)^(j+1) /
        (Nat.factorial (2*(j+1)+2):ℚ)) < (coeff n 0:ℚ)

lemma exact_test (hn : 0 < n) : OK n ↔ finiteTest n := by
  rw [radial hn]
  unfold tail radius finiteTest
  rw [← Rat.cast_lt (K:=ℝ)]
  push_cast
  rfl

theorem equivalent :
  (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let A := fun i : ℕ => ((Finset.univ : Finset (Fin (2*i+2) → Fin n)).filter
        (fun f => (∀ j, (f j).val ∈ P) ∧ (∑ j, (f j).val) = n)).card
      let F := fun z : ℂ => ∑ i ∈ Finset.range n,
        (A i : ℂ) * z^i / (Nat.factorial (2*i+2) : ℂ)
      ∀ z : ℂ, (n:ℝ)^2 * ‖z‖ ≤ k → 2*‖F z - F 0‖ < ‖F 0‖) ↔ ∀ n, G018Joint.danger n → finiteTest n := by
  constructor
  · intro h n hd
    exact (exact_test (by have := hd.1;omega)).mp (h n hd.1 hd.2.1)
  · intro h n hn he
    change OK n
    by_cases hd : G018Joint.danger n
    · exact (exact_test (by omega)).mpr (h n hd)
    exact off_set hn he hd

end
end G018Disc
#print axioms G018Disc.drop
#print axioms G018Disc.first_coef
#print axioms G018Disc.disc_tail
#print axioms G018Disc.from_count
#print axioms G018Disc.off_set
#print axioms G018Disc.radial
#print axioms G018Disc.rep_required
#print axioms G018Disc.exact_test
#print axioms G018Disc.equivalent
