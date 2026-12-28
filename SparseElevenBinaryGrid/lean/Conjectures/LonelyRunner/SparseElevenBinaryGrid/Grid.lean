import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Fourier

-- SPDX-License-Identifier: Apache-2.0
-- The strengthened density and deterministic grid proof use the preceding bounds.
noncomputable section
namespace SparseGrid
open Finset
open scoped BigOperators Classical
variable {p : ℕ} [NeZero p]

-- Grid-count argument adapted from our local proof 799dd9a54.
private noncomputable def lrGrid (d : ℕ) (a : ℝ) (j : Fin d) : ℝ :=
  Int.fract (a + (j.val : ℝ) / (d : ℝ))

private lemma lr_unique {d : ℕ} (i j : Fin d)
    (h : (d : ℤ) ∣ (i.val : ℤ) - j.val) : i = j := by
  apply Fin.ext
  by_contra hn
  have hpos : 0 < ((i.val : ℤ) - j.val).natAbs := by omega
  have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp h)
  omega

-- A signed numerator is reduced using Euclidean division, also for negative speeds.
private def lrResidue {d : ℕ} (hd : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x % (d : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < (d : ℤ) by exact_mod_cast hd)
    omega⟩

private lemma lr_residue_dvd {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (d : ℤ) ∣ x - ((lrResidue hd x).val : ℤ) := by
  refine ⟨x / (d : ℤ), ?_⟩
  dsimp [lrResidue]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (d : ℤ) ≠ 0))]
  linarith only [Int.emod_add_mul_ediv x (d : ℤ)]

private lemma lr_permute {d : ℕ} (hd : 0 < d) (u : ℤ) (hu : IsCoprime (d : ℤ) u) :
    Function.Bijective (fun j : Fin d => lrResidue hd (u * (j.val : ℤ))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i j hij
  have hi := lr_residue_dvd hd (u * (i.val : ℤ))
  have hj := lr_residue_dvd hd (u * (j.val : ℤ))
  dsimp only at hij
  rw [hij] at hi
  apply lr_unique
  apply hu.dvd_of_dvd_mul_left
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hi hj

-- Write the full time index as d times a block number plus its residue.
private lemma lr_count {h c d : ℕ} (hd : 0 < d) (hcd : h = c * d)
    (a : ℝ) (u : ℤ) (hu : IsCoprime (d : ℤ) u)
    (W : ℝ → Prop) [DecidablePred W] :
    (univ.filter (fun k : Fin h =>
        W (Int.fract (a + (u : ℝ) * k.val / (d : ℝ))))).card =
      c * (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
  subst h
  let e : Fin d ≃ Fin d := Equiv.ofBijective _ (lr_permute hd u hu)
  have step (i : Fin c) (j : Fin d) :
      Int.fract (a + (u : ℝ) * (finProdFinEquiv (i, j)).val / (d : ℝ)) =
        lrGrid d a (e j) := by
    have hz : (d : ℤ) ∣ u * (j.val : ℤ) - ((e j).val : ℤ) := lr_residue_dvd hd _
    obtain ⟨n, hn⟩ := hz
    have hreal : (u : ℝ) * j.val - (e j).val = (d : ℝ) * n := by exact_mod_cast hn
    apply Int.fract_eq_fract.mpr
    refine ⟨n + u * i.val, ?_⟩
    rw [finProdFinEquiv_apply_val]
    push_cast
    field_simp
    linarith only [hreal]
  rw [Finset.card_filter, ← Equiv.sum_comp (finProdFinEquiv (m := c) (n := d)),
    Fintype.sum_prod_type]
  calc
    _ = ∑ _i : Fin c, (univ.filter (fun j : Fin d => W (lrGrid d a j))).card := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.card_filter]
      apply Fintype.sum_equiv e
      intro j
      rw [step]
    _ = _ := by simp

-- Lift the closed arc across zero to one interval of length 100002*d/1000000 on the integer line.
private lemma lr_arc {d : ℕ} (hd : 0 < d) (a : ℝ) :
    (univ.filter (fun j : Fin d =>
      lrGrid d a j ≤ 50001 / 1000000 ∨ 949999 / 1000000 ≤ lrGrid d a j)).card ≤ 100002 * d / 1000000 + 1 := by
  let x : Fin d → ℝ := fun j => a + (j.val : ℝ) / (d : ℝ)
  let z : Fin d → ℤ := fun j =>
    if Int.fract (x j) ≤ 50001 / 1000000 then ⌊x j⌋ else ⌊x j⌋ + 1
  let J : Fin d → ℤ := fun j => (j.val : ℤ) - (d : ℤ) * z j
  let lo : ℝ := (-50001 / 1000000 - a) * (d : ℝ)
  let hi : ℝ := (50001 / 1000000 - a) * (d : ℝ)
  have bound : (Finset.Icc ⌈lo⌉ ⌊hi⌋).card ≤ 100002 * d / 1000000 + 1 := by
    have hreal : 1000000 * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ 100002 * (d : ℝ) := by
      have heq : 1000000 * (hi - lo) = 100002 * (d : ℝ) := by dsimp [hi, lo]; ring
      linarith only [Int.floor_le hi, Int.le_ceil lo, heq]
    have hz : 1000000 * (⌊hi⌋ - ⌈lo⌉) ≤ 100002 * (d : ℤ) := by exact_mod_cast hreal
    rw [Int.card_Icc]
    omega
  refine le_trans (Finset.card_le_card_of_injOn J ?_ ?_) bound
  · intro j hj
    have hj' : Int.fract (x j) ≤ 50001 / 1000000 ∨ 949999 / 1000000 ≤ Int.fract (x j) :=
      (Finset.mem_filter.mp hj).2
    have hcent : -50001 / 1000000 ≤ x j - (z j : ℝ) ∧ x j - (z j : ℝ) ≤ 50001 / 1000000 := by
      dsimp only [z]
      split
      · rename_i h
        change -50001 / 1000000 ≤ Int.fract (x j) ∧ Int.fract (x j) ≤ 50001 / 1000000
        exact ⟨le_trans (by norm_num) (Int.fract_nonneg _), h⟩
      · rename_i h
        have h1 := hj'.resolve_left h
        have h2 := Int.fract_lt_one (x j)
        unfold Int.fract at h1 h2
        push_cast
        constructor <;> linarith only [h1, h2]
    have hx : (x j - (z j : ℝ)) * d = a * d + (J j : ℝ) := by
      dsimp [x, J]
      push_cast
      field_simp
      ring
    have hp : 0 ≤ (d : ℝ) := by positivity
    apply Finset.mem_Icc.mpr
    refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · dsimp [lo]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.1 hp]
    · dsimp [hi]
      linarith only [hx, mul_le_mul_of_nonneg_right hcent.2 hp]
  · intro i _ j _ he
    apply lr_unique
    exact ⟨z i - z j, by dsimp only [J] at he; rw [mul_sub]; linarith only [he]⟩


lemma single_sep {h a : ℕ} (h₀ : 0 < h) (hp : 150000 < h / Nat.gcd h a)
    (k : ℤ) (hk : k.natAbs ≤ 378) (hd : (h : ℤ) ∣ k * (a : ℤ)) : k = 0 := by
  have hg := Nat.gcd_pos_of_pos_left a h₀
  have hm : h ∣ k.natAbs * a := by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natCast_dvd.mp hd
  have hdiv : h / Nat.gcd h a ∣ k.natAbs := by
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left h a),mul_left_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right h a)]
  by_contra hn
  have := Nat.le_of_dvd (by omega : 0 < k.natAbs) hdiv
  omega

lemma cross_sep {h a b : ℕ} (h₀ : 0 < h)
    (ha : 150000 < h / Nat.gcd h a) (hb : 150000 < h / Nat.gcd h b)
    (hs : ∀ k m : ℤ, 0 < k.natAbs → k.natAbs ≤ 378 → 0 < m.natAbs → m.natAbs ≤ 378 →
      ¬ ((h : ℤ) ∣ k * (a:ℤ) + m * (b:ℤ))) :
    Sep (a : ZMod h) (b : ZMod h) := by
  intro k m hk hm he
  have hd : (h : ℤ) ∣ k * (a:ℤ) + m * (b:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact he
  by_cases h₁ : k = 0
  · exact ⟨h₁,single_sep h₀ hb m hm (by simpa [h₁] using hd)⟩
  by_cases h₂ : m = 0
  · exact ⟨single_sep h₀ ha k hk (by simpa [h₂] using hd),h₂⟩
  exact (hs k m (by omega) hk (by omega) hm hd).elim

def speeds (h : ℕ) (a : I → ℕ) : V h := fun i => a i

lemma time_sum (F : ZMod p → ℝ) : ∑ l, F l = ∑ j : Fin p, F (j.val : ZMod p) := by
  let e : Fin p ≃ ZMod p :=
    { toFun := fun j => (j.val : ZMod p)
      invFun := fun l => ⟨l.val,l.val_lt⟩
      left_inv := by intro j; exact Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun l => ZMod.natCast_zmod_val l }
  exact (e.sum_comp F).symm

lemma time_fract (a : I → ℕ) (z : I → ℝ) (i : I) (j : ℕ) :
    Int.fract (X (speeds p a) z i (j : ZMod p)) =
      Int.fract (z i + (j : ℝ) * a i / p) := by
  have hp := NeZero.pos p
  unfold X speeds
  rw [← Nat.cast_mul,ZMod.val_natCast]
  have he : (↑j : ℝ) * a i = ↑(j * a i % p) + (p:ℝ) * ↑(j * a i / p) := by
    exact_mod_cast (Nat.mod_add_div (j * a i) p).symm
  rw [he,add_div,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
    ← add_assoc, Int.fract_add_natCast]

lemma single_count (a : I → ℕ) (z : I → ℝ) (i : I)
    (hp : 150000 < p / Nat.gcd p (a i)) :
    ∑ l, W (speeds p a) z i l ≤ (10001 / 100000) * p := by
  let c := Nat.gcd p (a i)
  let d := p / c
  let u := a i / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (NeZero.pos p)
  change 150000 < d at hp
  have hd : 0 < d := by omega
  have hcd : c*d = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hcu : c*u = a i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu : IsCoprime (d : ℤ) (u : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hc
  let T := fun t : ℝ => t ≤ 50001/1000000 ∨ 949999/1000000 ≤ t
  rw [time_sum]
  have hs : (∑ j : Fin p, W (speeds p a) z i (j.val : ZMod p)) =
      ((univ.filter (fun j : Fin p =>
        T (Int.fract (z i + ((u : ℤ) : ℝ) * j.val / (d:ℝ))))).card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    unfold W Wide
    rw [time_fract,Int.cast_natCast,show (j.val:ℝ) * a i / p = (u:ℝ) * j.val / d by
      rw [← hcu,← (show (c:ℝ) * (d:ℝ) = p by exact_mod_cast hcd)]
      push_cast
      field_simp]
    unfold T
    split_ifs <;> rfl
  rw [hs,lr_count hd hcd.symm (z i) (u:ℤ) hu T,Nat.cast_mul]
  have hb := lr_arc hd (z i)
  let n := (univ.filter (fun j : Fin d => T (lrGrid d (z i) j))).card
  change n ≤ 100002*d/1000000+1 at hb
  have hle : 100000 * n ≤ 10001 * d := by omega
  have hle' : 100000 * (n:ℝ) ≤ 10001 * d := by exact_mod_cast hle
  have hcd' : (c:ℝ) * (d:ℝ) = p := by exact_mod_cast hcd
  change (c:ℝ) * n ≤ _
  linarith only [mul_le_mul_of_nonneg_left hle' (by positivity : (0:ℝ) ≤ c),hcd']

def point (h : ℕ) (a : I → ℕ) (φ : I → ℚ) (i : I) (j : ℕ) : ℚ :=
  Int.fract (φ i + (j:ℚ) * (a i:ℚ) / (h:ℚ))

abbrev Good (x : I → ℕ → ℚ) (j : ℕ) :=
  ∀ i, 50001/1000000 < x i j ∧ x i j < 949999/1000000

lemma full_count (a : I → ℕ) (φ : I → ℚ) (j : ℕ) :
    1 - cover (speeds p a) (fun i => φ i) univ (j : ZMod p) =
      if Good (point p a φ) j then 1 else 0 := by
  have h (i : I) : Wide (X (speeds p a) (fun i => φ i) i (j : ZMod p)) ↔
      ¬ (50001/1000000 < point p a φ i j ∧ point p a φ i j < 949999/1000000) := by
    have ht : Int.fract (X (speeds p a) (fun i => φ i) i (j : ZMod p)) =
        (point p a φ i j : ℝ) := by
      rw [time_fract,point,Rat.cast_fract]
      push_cast
      rfl
    rw [Wide,ht,not_and_or,not_lt,not_lt]
    rw [← show ((50001/1000000:ℚ):ℝ) = 50001/1000000 by norm_num,
      ← show ((949999/1000000:ℚ):ℝ) = 949999/1000000 by norm_num,
      Rat.cast_le,Rat.cast_le]
  have ht : (∃ i ∈ (univ : Finset I), Wide (X (speeds p a) (fun i => φ i) i (j : ZMod p))) ↔
      ¬ Good (point p a φ) j := by simp only [mem_univ,true_and,h,Good,not_forall]
  unfold cover
  by_cases hg : Good (point p a φ) j
  · rw [ite_eq_right (mt ht.mp (not_not_intro hg)),ite_eq_left hg,sub_zero]
  · rw [ite_eq_left (ht.mpr hg),ite_eq_right hg,sub_self]

lemma density (supplied : Sandwich) {h : ℕ} (a : I → ℕ) (φ : I → ℚ)
    (hh : 0 < h) (hp : ∀ i, 150000 < h / Nat.gcd h (a i)) (color : I → Fin 3)
    (hs : Function.Surjective color)
    (hd : ∀ i j : I, color i ≠ color j → ∀ k m : ℤ,
      0 < k.natAbs → k.natAbs ≤ 378 → 0 < m.natAbs → m.natAbs ≤ 378 →
      ¬ ((h : ℤ) ∣ k * (a i:ℤ) + m * (a j:ℤ))) :
    h < 10000 * ((range h).filter (Good (point h a φ))).card := by
  let _ : NeZero h := ⟨hh.ne'⟩
  have hc := wide_count supplied (speeds h a) (fun i => φ i) color hs
    (fun i j hij => cross_sep hh (hp i) (hp j) (hd i j hij))
    (fun i => single_count _ _ i (hp i))
  rw [time_sum,Fin.sum_univ_eq_sum_range
    (fun j => 1 - cover (speeds h a) (fun i => φ i) univ (j : ZMod h))] at hc
  simp only [full_count,sum_boole] at hc
  exact_mod_cast hc

-- The compression uses the least original time in each occupied box.
def cell (M : ℕ) (x : I → ℕ → ℚ) (j : ℕ) (i : I) : ℤ := ⌊(M:ℚ) * x i j⌋

def prune (key : ℕ → I → ℤ) (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun j => ∀ t ∈ C, key t = key j → j ≤ t)

def extend (h k : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A ∪ A.image (fun j => (j + 2 ^ k) % h)

def grid (h : ℕ) (key : ℕ → I → ℤ) : ℕ → Finset ℕ :=
  Nat.rec (motive := fun _ => Finset ℕ) {0} (fun k A => prune key (extend h k A))

lemma pick (key : ℕ → I → ℤ) {j : ℕ} {C : Finset ℕ} (hj : j ∈ C) :
    ∃ r ∈ prune key C, key r = key j := by
  obtain ⟨r,hr,hmin⟩ := exists_min_image (C.filter (fun t => key t = key j))
    id ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
  exact ⟨r,mem_filter.mpr ⟨h₁,fun t ht he => hmin t (mem_filter.mpr ⟨ht,he.trans h₂⟩)⟩,h₂⟩

lemma no_dup (h k : ℕ) (key : ℕ → I → ℤ) :
    Set.InjOn key ↑(grid h key k) := by
  intro j hj t ht he
  change j ∈ grid h key k at hj
  change t ∈ grid h key k at ht
  cases k with
  | zero => simp [grid] at hj ht; exact hj.trans ht.symm
  | succ k =>
    change j ∈ prune key (extend h k (grid h key k)) at hj
    change t ∈ prune key (extend h k (grid h key k)) at ht
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    exact le_antisymm (hj' t ht he.symm) (ht' j hj he)

lemma stays {h : ℕ} (hh : 0 < h) (key : ℕ → I → ℤ) (k : ℕ) :
    grid h key k ⊆ range h := by
  induction k with
  | zero => simp [grid,hh]
  | succ k ih =>
    intro t ht
    change t ∈ prune key (extend h k (grid h key k)) at ht
    rcases mem_union.mp (mem_filter.mp ht).1 with h₁|h₂
    · exact ih h₁
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h₂
      exact mem_range.mpr (Nat.mod_lt _ hh)

lemma grid_size {h M : ℕ} (a : I → ℕ) (φ : I → ℚ) (hM : 0 < M) (k : ℕ) :
    (grid h (cell M (point h a φ)) k).card ≤ M ^ 11 := by
  let key := cell M (point h a φ)
  have lo (j i) : 0 ≤ key j i :=
    Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hi (j i) : key j i < (M:ℤ) := by
    apply Int.floor_lt.mpr
    rw [Int.cast_natCast]
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
  let f : ℕ → I → Fin M := fun j i => ⟨(key j i).toNat,(Int.toNat_lt (lo j i)).mpr (hi j i)⟩
  rw [← show (univ : Finset (I → Fin M)).card = M^11 by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]]
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro j hj t ht he
  apply no_dup h k key hj ht
  funext i
  have h₁ : (key j i).toNat = (key t i).toNat := congrArg Fin.val (congrFun he i)
  have := lo j i
  have := lo t i
  omega

lemma same_cell {M : ℕ} (hM : 0 < M) (x : I → ℕ → ℚ) {j t : ℕ}
    (he : cell M x j = cell M x t) (i : I) : |x i j - x i t| ≤ 1 / (M:ℚ) := by
  have h₁ := Int.floor_le ((M:ℚ) * x i j)
  have h₂ := Int.lt_floor_add_one ((M:ℚ) * x i j)
  have he' : ⌊(M:ℚ) * x i j⌋ = ⌊(M:ℚ) * x i t⌋ := congrFun he i
  rw [he'] at h₁ h₂
  rw [abs_le]
  have hm : (0:ℚ) < M := by positivity
  rw [← neg_div,div_le_iff₀ hm, le_div_iff₀ hm]
  constructor <;> linarith only [h₁,h₂,Int.floor_le ((M:ℚ)*x i t),Int.lt_floor_add_one ((M:ℚ)*x i t)]

lemma across_bit {h : ℕ} (hh : 0 < h) (a : I → ℕ) (φ : I → ℚ)
    (i : I) (t j s : ℕ) :
    ∃ n : ℤ, point h a φ i ((t+s) % h) - point h a φ i (j+s) =
      point h a φ i t - point h a φ i j + n := by
  let y := fun k : ℕ => φ i + (k:ℚ) * a i / h
  have he : ((t:ℚ) + s) = ↑((t+s) % h) + (h:ℚ) * ↑((t+s) / h) :=
    by exact_mod_cast (Nat.mod_add_div (t+s) h).symm
  have hy : y ((t+s) % h) - y (j+s) = y t - y j - ↑((t+s)/h) * (a i:ℚ) := by
    unfold y
    rw [show (↑((t+s) % h):ℚ) = t + (s:ℚ) - h * ↑((t+s) / h) by linarith only [he]]
    push_cast
    field_simp
    ring
  refine ⟨⌊y t⌋ - ⌊y j⌋ - ⌊y ((t+s) % h)⌋ + ⌊y (j+s)⌋ - ↑((t+s)/h : ℕ) * (a i:ℤ), ?_⟩
  change Int.fract (y _) - Int.fract (y _) = Int.fract (y _) - Int.fract (y _) + _
  simp only [Int.fract,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linarith only [hy]

-- Each index of length at most k is represented, with at most one box of circular error per bit.
lemma represents {h M : ℕ} (hh : 0 < h) (hM : 0 < M) (a : I → ℕ) (φ : I → ℚ)
    (k j : ℕ) (hj : j < 2^k) :
    ∃ r ∈ grid h (cell M (point h a φ)) k, ∀ i, ∃ n : ℤ,
      |point h a φ i r - point h a φ i j - n| ≤ (k:ℚ) / M := by
  let x := point h a φ
  let key := cell M x
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; exact hj
    subst j
    exact ⟨0,by simp [grid], fun i => ⟨0,by simp⟩⟩
  | succ k ih =>
    have hj' : ∃ v s : ℕ, v < 2^k ∧ (s = 0 ∨ s = 2^k) ∧ j = v+s := by
      rw [pow_succ] at hj
      by_cases hv : j < 2^k
      · exact ⟨j,0,hv,Or.inl rfl,rfl⟩
      · exact ⟨j-2^k,2^k,by omega,Or.inr rfl,by omega⟩
    obtain ⟨v,s,hv,hs,rfl⟩ := hj'
    obtain ⟨t,ht,ht'⟩ := ih v hv
    have hc : (t+s) % h ∈ extend h k (grid h key k) := by
      rcases hs with rfl|rfl
      · rw [add_zero,Nat.mod_eq_of_lt (mem_range.mp (stays hh key k ht))]
        exact mem_union_left _ ht
      · exact mem_union_right _ (mem_image.mpr ⟨t,ht,rfl⟩)
    obtain ⟨r,hr,he⟩ := pick key hc
    refine ⟨r,hr,fun i => ?_⟩
    obtain ⟨n,hn⟩ := ht' i
    obtain ⟨m,hm⟩ := across_bit hh a φ i t v s
    refine ⟨n+m,?_⟩
    have he' := same_cell hM x he i
    push_cast
    change |x i r - x i (v+s) - ((n:ℚ) + m)| ≤ _
    change x i ((t+s) % h) - x i (v+s) = x i t - x i v + m at hm
    change |x i t - x i v - n| ≤ (k:ℚ) / M at hn
    rw [abs_le] at he' hn ⊢
    rw [add_div]
    constructor <;> linarith only [he'.1,he'.2,hn.1,hn.2,hm]

-- In the interior of the majorant's gap the error cannot wrap around.
lemma retain (x y : ℚ) (n : ℤ)
    (h₀ : 0 ≤ x) (h₁ : x < 1) (hy : 50001/1000000 < y ∧ y < 949999/1000000)
    (he : |x - y - n| ≤ 1/2000000) : 1/20 < x ∧ x < 19/20 := by
  rw [abs_le] at he
  have hn : (-1:ℚ) < n ∧ (n:ℚ) < 1 := by constructor <;> linarith
  have hz : (-1:ℤ) < n ∧ n < 1 := by exact_mod_cast hn
  rw [show n = 0 by omega,Int.cast_zero] at he
  constructor <;> linarith

lemma compressed {h : ℕ} (a : I → ℕ) (φ : I → ℚ) (hh : 0 < h)
    (hd : h < 10000 * ((range h).filter (Good (point h a φ))).card) :
    let b := Nat.log 2 (h - 1) + 1
    let M := 2000000 * b
    let R := grid h (cell M (point h a φ))
    (∀ k ≤ b, (R k).card ≤ M ^ 11 ∧ R k ⊆ range h) ∧
    ∃ r ∈ R b, ∀ i, 1/20 < point h a φ i r ∧ point h a φ i r < 19/20 := by
  intro b M R
  have hb : 0 < b := Nat.succ_pos _
  have hm : 0 < M := Nat.mul_pos (by decide) hb
  refine ⟨fun k _ => ⟨grid_size a φ hm k,stays hh _ k⟩,?_⟩
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < ((range h).filter (Good (point h a φ))).card by omega)
  obtain ⟨hj,hg⟩ := mem_filter.mp hj
  have ht : j < 2^b := lt_of_le_of_lt (Nat.le_sub_one_of_lt (mem_range.mp hj))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h-1))
  obtain ⟨r,hr,hrep⟩ := represents hh hm a φ b j ht
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨n,hn⟩ := hrep i
  have he : (b:ℚ) / M = 1/2000000 := by
    unfold M
    push_cast
    field_simp
  rw [he] at hn
  exact retain _ _ n (Int.fract_nonneg _) (Int.fract_lt_one _) (hg i) hn

end SparseGrid
end
