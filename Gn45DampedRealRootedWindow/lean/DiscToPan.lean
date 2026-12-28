import DiscReduction

/-!
The all-centers disc assertion implies the open Pan W1 condition under
Dirichlet GRH. In one direction we use the coefficient at z and in the
other the sparse input on the two halves of a four-prime representation.
OpenAI GPT-6 with Codex.
-/
namespace G018Disc
open G018Transfer Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {p m n i : ℕ}

lemma coeff_zero (n : ℕ) : coeff n 0 = A n := by
  refine le_antisymm ?_ (first_coef n)
  unfold coeff A R
  apply card_le_card_of_injOn (fun f => (f 0).val)
  · intro f hf
    obtain ⟨_,hp,he⟩ := mem_filter.mp hf
    change (∑ j : Fin 2, (f j).val) = n at he
    rw [Fin.sum_univ_two] at he
    have hs : n-(f 0).val=(f 1).val := by omega
    exact mem_filter.mpr ⟨hp 0,by rw [hs];exact hp 1⟩
  intro f hf g hg h
  have h₁ := (mem_filter.mp hf).2.2
  have h₂ := (mem_filter.mp hg).2.2
  change (∑ j : Fin 2, (f j).val) = n at h₁
  change (∑ j : Fin 2, (g j).val) = n at h₂
  rw [Fin.sum_univ_two] at h₁ h₂
  change (f 0).val=(g 0).val at h
  funext j
  change Fin 2 at j
  fin_cases j
  · exact Fin.ext h
  exact Fin.ext (show (f 1).val=(g 1).val by omega)

lemma linear_cost (hn : 2 ≤ n) (h : OK n) :
    (width n:ℝ) * coeff n 1 < 6 * (n:ℝ)^2 * A n := by
  have hr := (radial (by omega : 0<n)).mp h
  rw [coeff_zero] at hr
  have hp : 0 ≤ radius n := by unfold radius;positivity
  have ht : (coeff n 1:ℝ)*radius n / 24 ≤ tail n (radius n) := by
    unfold tail
    have hh : 0 ∈ range (n-1) := mem_range.mpr (by omega)
    refine le_trans ?_ (single_le_sum (f:=fun j : ℕ =>
      (coeff n (j+1):ℝ)*radius n^(j+1)/(Nat.factorial (2*(j+1)+2):ℝ))
      (fun _ _ => by positivity) hh)
    norm_num [Nat.factorial]
  have hh : (coeff n 1:ℝ)*radius n < 6*A n := by linarith
  unfold radius at hh
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)] at hh
  linarith only [hh]

lemma pair_facts (h : p ∈ pool m m) (hm : m ≤ n) :
    p ∈ P n ∧ m-p ∈ P n ∧ p < n ∧ m-p < n ∧ p ≤ m := by
  simp only [pool,P,mem_filter,mem_Ico] at h ⊢
  exact ⟨⟨⟨by omega,by omega⟩,h.1.2⟩,⟨⟨by omega,by omega⟩,h.2.2⟩,by omega,by omega,by omega⟩

lemma four_count (s : Finset ℕ) (hs : ∀ i ∈ s, 2*i ≤ n) :
    ∑ i ∈ s, A (2*i)*A (n-2*i) ≤ coeff n 1 := by
  let S := s.sigma (fun i => pool (2*i) (2*i) ×ˢ pool (n-2*i) (n-2*i))
  have hcard : S.card = ∑ i ∈ s, A (2*i)*A (n-2*i) := by
    simp only [S,card_sigma,card_product,A,R]
  have h (x : ↥S) := mem_sigma.mp x.2
  have hl (x : ↥S) := hs x.1.1 (h x).1
  have h₁ (x : ↥S) := pair_facts (mem_product.mp (h x).2).1 (hl x)
  have h₂ (x : ↥S) := pair_facts (mem_product.mp (h x).2).2 (Nat.sub_le n (2*x.1.1))
  let f (x : ↥S) : Fin 4 → Fin n :=
    ![⟨x.1.2.1,(h₁ x).2.2.1⟩,⟨2*x.1.1-x.1.2.1,(h₁ x).2.2.2.1⟩,
      ⟨x.1.2.2,(h₂ x).2.2.1⟩,⟨n-2*x.1.1-x.1.2.2,(h₂ x).2.2.2.1⟩]
  have hf (x : ↥S) : f x ∈ rows n 1 := by
    rw [rows,mem_filter]
    refine ⟨mem_univ _,?_,?_⟩
    · intro i
      change Fin 4 at i
      fin_cases i
      · exact (h₁ x).1
      · exact (h₁ x).2.1
      · exact (h₂ x).1
      exact (h₂ x).2.1
    change (∑ j : Fin 4, (f x j).val)=n
    rw [Fin.sum_univ_four]
    change x.1.2.1 + (2*x.1.1-x.1.2.1) + x.1.2.2 + (n-2*x.1.1-x.1.2.2)=n
    have := (h₁ x).2.2.2.2
    have := (h₂ x).2.2.2.2
    have := hl x
    omega
  let g : ↥S → ↥(rows n 1) := fun x => ⟨f x,hf x⟩
  have hg : Function.Injective g := by
    intro x y he
    have eq (i : Fin 4) : (f x i).val = (f y i).val :=
      congrArg Fin.val (congrFun (congrArg Subtype.val he) i)
    have h0 : x.1.2.1 = y.1.2.1 := eq 0
    have h1 : 2*x.1.1-x.1.2.1 = 2*y.1.1-y.1.2.1 := eq 1
    have h2 : x.1.2.2 = y.1.2.2 := eq 2
    have := (h₁ x).2.2.2.2
    have := (h₁ y).2.2.2.2
    exact Subtype.ext (Sigma.ext (by omega) (heq_of_eq (Prod.ext h0 h2)))
  rw [← hcard]
  simpa only [Fintype.card_coe,coeff] using Fintype.card_le_of_injective g hg

def mid (n : ℕ) := Icc ((n+5)/6) (n/3)
def both (n : ℕ) := (mid n).filter fun i =>
  ¬G018Joint.danger (2*i) ∧ ¬G018Joint.danger (n-2*i)

lemma typically (h : G018Pan.Line) :
    ∀ᶠ n : ℕ in atTop, 100*(G018Joint.marked n).card ≤ n := by
  obtain ⟨C,hc,hh⟩ := G018Joint.cardinal h (by norm_num : (0:ℝ) < 1/4)
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,hu.eventually_ge_atTop (100*C)] with n hn hv
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hv' : 100*C ≤ (n:ℝ)^((1:ℝ)/4) := hv
  have hr := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ (n:ℝ)^(1/2+1/4:ℝ))
  rw [← Real.rpow_add hp,show (1/4:ℝ)+(1/2+1/4)=1 by norm_num,Real.rpow_one] at hr
  suffices 100*((G018Joint.marked n).card:ℝ) ≤ n by exact_mod_cast this
  linarith only [hh n hn,hr]

lemma both_card (hn : 196608 ≤ n) (hs : 100*(G018Joint.marked n).card ≤ n) :
    n ≤ 7*(both n).card := by
  let S := mid n
  let a := S.filter (fun i => G018Joint.danger (2*i))
  let b := S.filter (fun i => G018Joint.danger (n-2*i))
  have ha : a.card ≤ (G018Joint.marked n).card := by
    apply card_le_card_of_injOn (fun i => 2*i)
    · intro i hi
      obtain ⟨ht,hg⟩ := mem_filter.mp hi
      have hv := mem_Icc.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),hg⟩
    intro x _ y _ he
    dsimp at he;omega
  have hb : b.card ≤ (G018Joint.marked n).card := by
    apply card_le_card_of_injOn (fun i => n-2*i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),(mem_filter.mp hi).2⟩
    intro x hx y hy he
    have hx' : x ∈ mid n := (mem_filter.mp hx).1
    have hy' : y ∈ mid n := (mem_filter.mp hy).1
    simp only [mid,mem_Icc] at hx' hy'
    dsimp at he;omega
  have hsub : mid n ⊆ both n ∪ (a ∪ b) := by
    intro i hi
    simp only [both,a,b,S,mem_filter,mem_union]
    tauto
  have hu := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le a b) _))
  rw [mid,Nat.card_Icc] at hu
  omega

lemma lower_at (h : m ≤ n) (hl : 65536 ≤ m) (he : Even m) (hd : ¬G018Joint.danger m) :
    1.315*(m:ℝ) ≤ (A m:ℝ)*L n := by
  apply (G018Joint.safe hl he hd).2.1.trans
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (Real.log_natCast_nonneg m)
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h)) 2

lemma pair_lb (hn : 196608 ≤ n) (he : Even n) (hi : i ∈ both n) :
    (7/20:ℝ)*n^2 ≤ (A (2*i):ℝ) * A (n-2*i) * L n^2 := by
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp hi
  rw [mid,mem_Icc] at ht
  rw [Nat.even_iff] at he
  have h₁ := lower_at (show 2*i ≤ n by omega) (by omega) (even_two_mul i) ha
  have h₂ := lower_at (Nat.sub_le n (2*i)) (by omega) (by rw [Nat.even_iff];omega) hb
  have hlo : (n:ℝ) ≤ 3*((2*i:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(2*i) by omega)
  have hhi : 3*((2*i:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show 3*(2*i) ≤ 2*n by omega)
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have heq : ((n-2*i:ℕ):ℝ) = (n:ℝ)-((2*i:ℕ):ℝ) := Nat.cast_sub (by omega)
  have hm := mul_le_mul h₁ h₂ (by positivity) ((show 0≤1.315*((2*i:ℕ):ℝ) by positivity).trans h₁)
  rw [heq] at hm
  linarith only [hprod,hm,sq_nonneg (n:ℝ)]

theorem four_lb (h : G018Pan.Line) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (n:ℝ)^3/20 ≤ (coeff n 1:ℝ)*Real.log n^4 := by
  filter_upwards [eventually_ge_atTop 196608,typically h] with n hn hs he
  have hv : (n:ℝ) ≤ 7*(both n).card := by exact_mod_cast both_card hn hs
  have hsub (i : ℕ) (hi : i ∈ both n) : 2*i ≤ n := by
    have := (mem_Icc.mp (mem_filter.mp hi).1).2
    omega
  have hu : (∑ i ∈ both n, (A (2*i):ℝ)*A (n-2*i)) ≤ coeff n 1 := by
    exact_mod_cast four_count (both n) hsub
  have ht := sum_le_sum (s:=both n) (fun _ hi => pair_lb hn he hi)
  rw [sum_const,nsmul_eq_mul,← sum_mul] at ht
  have hw := mul_le_mul_of_nonneg_right hu (sq_nonneg (L n))
  unfold L at ht hw
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (n:ℝ)),ht,hw]

theorem rate (h : G018Pan.Line) :
    ∀ᶠ n : ℕ in atTop, Even n → OK n →
      (n:ℝ)*width n < 120*(A n:ℝ)*Real.log n^4 := by
  filter_upwards [eventually_ge_atTop 2,four_lb h] with n hn hh he hd
  have hl : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hu := mul_lt_mul_of_pos_right (linear_cost hn hd)
    (by positivity : 0 < Real.log n^4)
  have hx := mul_le_mul_of_nonneg_right (hh he) (Nat.cast_nonneg (α:=ℝ) (width n))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (n:ℝ))
  linarith only [hu,hx]

lemma mangoldt_lower (n : ℕ) : (A n:ℝ) ≤ Goldbach.SingleN.rN n := by
  have hr : Goldbach.SingleN.rN n = conv n := by rw [conv,G018Mean.range_eq];rfl
  have hp {p : ℕ} (h : p ∈ P n) : 1 ≤ ArithmeticFunction.vonMangoldt p := by
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hi).1
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact (show 1 ≤ Real.log 3 by linarith only [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) ht)
  rw [hr,conv_range]
  calc
    _ = ∑ _p ∈ pool n n, (1:ℝ) := by simp [A,R]
    _ ≤ ∑ p ∈ pool n n, ArithmeticFunction.vonMangoldt p *
        ArithmeticFunction.vonMangoldt (n-p) := by
      apply sum_le_sum
      intro p h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact one_le_mul_of_one_le_of_one_le (hp h₁) (hp h₂)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p h
        exact mem_range.mpr (Nat.lt_succ_of_le (pair_facts h (le_refl n)).2.2.2.2)
      exact fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg

theorem eventual_disc_to_pan (h : G018Pan.Line) (hc : ∀ᶠ n : ℕ in atTop, Even n → OK n) :
    G018Pan.W := by
  apply (G018Pan.half_iff (G018Pan.pan_control h)).mpr
  filter_upwards [eventually_ge_atTop 2,rate h,hc,
    G018Transfer.tiny_log (1/2) (by norm_num) (1/120) (by norm_num) 8]
    with n hn hr hd ht he
  have hl := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
  have hw : (1:ℝ) ≤ width n := by exact_mod_cast (show 1 ≤ width n by unfold width;omega)
  have hu := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) hw).trans (hr he (hd he)).le
  rw [← Real.sqrt_eq_rpow] at ht
  have hh := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg n)
  rw [← mul_assoc,mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg n)] at hh
  apply le_trans _ (mangoldt_lower n)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.log n ^ 4)
  linarith only [hh,hu]

end
end G018Disc

theorem G018Disc.disc_implies_pan (h : G018Pan.Line) :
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
      ∀ z : ℂ, (n:ℝ)^2 * ‖z‖ ≤ k → 2*‖F z - F 0‖ < ‖F 0‖) →
  (by
  classical
  exact
    ∃ δ : ℝ, δ ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        let K := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊
        let M : ℝ :=
          -(∑ d ∈ Finset.Icc 1 (N - 1),
            if Nat.Coprime N d then
              (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
                (((N - d * (K + 1) : ℕ) : ℝ) / (Nat.totient d : ℝ))
            else 0)
        let T : ℝ :=
          ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 ((N - 1) / k),
            (ArithmeticFunction.moebius j : ℝ) * Real.log (j : ℝ) *
              ArithmeticFunction.vonMangoldt (N - k * j)
        T ≤ M - (N : ℝ) ^ (1 - δ) * (Real.log (N : ℝ)) ^ 4) := by
  intro hd
  apply G018Disc.eventual_disc_to_pan h
  filter_upwards [Filter.eventually_ge_atTop 65536] with n hn he using hd n hn he

#print axioms G018Disc.coeff_zero
#print axioms G018Disc.linear_cost
#print axioms G018Disc.four_count
#print axioms G018Disc.both_card
#print axioms G018Disc.four_lb
#print axioms G018Disc.rate
#print axioms G018Disc.mangoldt_lower
#print axioms G018Disc.eventual_disc_to_pan
#print axioms G018Disc.disc_implies_pan
