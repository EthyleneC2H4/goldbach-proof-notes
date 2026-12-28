import ChartBounds
namespace G018Wheel
noncomputable section
open Finset G018AP
variable {c : Cfg} {k u t i j n A U : Nat} {l r : Nat → Nat}

def sample (c : Cfg) (j : Nat) (x : ℝ) :=
  mass c.q (c.atR j) ⌊x⌋₊

def primePart (c : Cfg) (j : Nat) (x : ℝ) :=
  logSum (primeSlice c.q (c.atR j) ⌊x⌋₊)

def Correction (c : Cfg) : Prop :=
  ∀ k < 1272, ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x →
    ↑(30*offset k : Nat) ≤ x → x < ↑(30*(offset k+Width) : Nat) →
    |1000000*sample c j x - (1000000*(first:ℝ)/c.φ + 1000000*primePart c j x +
      bias c (offset k) j)| ≤ 12000000000

structure CheckedTo (c : Cfg) (A U : Nat) : Prop where
  upper : ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x < A →
    sample c j x ≤ x/c.φ + x/24000
  lower : ∀ j < c.d, (c.atR j).Coprime c.q → ∀ x : ℝ, 2000000000 ≤ x → x < U →
    x/c.φ ≤ sample c j x + x/24000

def Valid (c : Cfg) (k t : Nat) (st : State) : Prop :=
  st.ok = true → (∃ l r : Nat → Nat,
    st.lo = tiles c.w c.d l ∧ st.hi = tiles c.w c.d r ∧ Accurate c (offset k) t l r) ∧
    CheckedTo c (c.low (offset k) t) (c.high (offset k) t)

theorem tol_real {x : ℝ} (h : (A:ℝ) ≤ x) :
    (tol A:ℝ) ≤ 1000000*(x/24000) := by
  have h₁ : (tol A:ℝ)*3 ≤ (A:ℝ)*125 := by
    exact_mod_cast Nat.div_mul_le_self (A*125) 3
  linarith

theorem mainPiece_real (hc : Sound c) (h : first ≤ A) :
    let T := 1000000*(A:ℝ)/c.φ - 1000000*(first:ℝ)/c.φ
    (mainPiece c A:ℝ) ≤ T ∧ T ≤ (mainPiece c A:ℝ)+1 := by
  intro T
  have hφ : (0:ℝ) < c.φ := by exact_mod_cast hc.phip
  have he : T = (((A-first)*1000000:Nat):ℝ)/c.φ := by
    unfold T
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h,← sub_div]
    ring
  rw [he]
  constructor
  · rw [le_div_iff₀ hφ]
    exact_mod_cast Nat.div_mul_le_self ((A-first)*1000000) c.φ
  · apply le_of_lt
    rw [div_lt_iff₀ hφ]
    have hm : (A-first)*1000000 < (mainPiece c A + 1)*c.φ :=
      (Nat.div_lt_iff_lt_mul hc.phip).mp (Nat.lt_succ_self _)
    exact_mod_cast hm

theorem upper_sound (hc : Sound c) (hl : first ≤ A) {x ψ θ : ℝ}
    (ha : (A:ℝ) ≤ x) {v R : Nat}
    (hθ : 1000000*θ ≤ v)
    (hbox : |1000000*ψ - (1000000*(first:ℝ)/c.φ + 1000000*θ + R)| ≤ 12000000000)
    (hb : v + R + 12000000000 ≤ tol A + mainPiece c A) :
    ψ ≤ x/c.φ + x/24000 := by
  have h' : (v:ℝ) + R + 12000000000 ≤ (tol A:ℝ) + mainPiece c A := by exact_mod_cast hb
  have hu := (mainPiece_real hc hl).1
  have hv := div_le_div_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) c.φ)
  rw [mul_div_assoc] at hu
  linarith only [h',hu,hv,hθ,(abs_le.mp hbox).2,tol_real ha]

theorem lower_sound (hc : Sound c) (hl : first ≤ U) {x ψ θ : ℝ}
    (ha : (A:ℝ) ≤ x) (hx : x ≤ (U:ℝ)) {v R : Nat}
    (hθ : (v:ℝ) ≤ 1000000*θ)
    (hbox : |1000000*ψ - (1000000*(first:ℝ)/c.φ + 1000000*θ + R)| ≤ 12000000000)
    (hb : mainPiece c U + 12000000001 ≤ tol A + v + R) :
    x/c.φ ≤ ψ + x/24000 := by
  have h' : (mainPiece c U:ℝ) + 12000000001 ≤ (tol A:ℝ) + v + R := by exact_mod_cast hb
  have hu := (mainPiece_real hc hl).2
  have hv := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) c.φ)
  rw [mul_div_assoc] at hu
  linarith only [h',hu,hv,hθ,(abs_le.mp hbox).1,tol_real ha]

theorem logSum_mono {x y : Finset Nat} (h : x ⊆ y) : logSum x ≤ logSum y := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  by_cases he : i = 0
  · simp [he]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))

def ReadyBudget (c : Cfg) (u A U : Nat) (l r : Nat → Nat) : Prop :=
  2000000000 ≤ U → ∀ j < c.d, (c.atR j).Coprime c.q →
    Budget c u A U j (l j) (r j)

lemma first_le_low (c : Cfg) (k t : Nat) : first ≤ c.low (offset k) t := by
  have h := (limits c (offset k) t).1
  have he := low_floor k
  unfold first
  omega

theorem step_checked (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    (h₀ : Accurate c (offset k) t l r)
    {l' r' : Nat → Nat} (h₁ : Accurate c (offset k) (t+1) l' r')
    (hB : ReadyBudget c (offset k) (c.low (offset k) t) (c.high (offset k) (t+1)) l r')
    (hpre : CheckedTo c (c.low (offset k) t) (c.high (offset k) t)) :
    CheckedTo c (c.low (offset k) (t+1)) (c.high (offset k) (t+1)) := by
  let u := offset k
  let A := c.low u t
  let U := c.high u (t+1)
  have ha0 : first ≤ A := first_le_low _ _ _
  have hu0 : first ≤ U := (first_le_low c k (t+1)).trans (low_le_high _ _ _)
  have env (j : Nat) (hj : j < c.d) (ha : (c.atR j).Coprime c.q) (x : ℝ)
      (hb : 2000000000 ≤ x) (hs : (A:ℝ) ≤ x) (he : x < U) :
      Budget c u A U j (l j) (r' j) ∧
      |1000000*sample c j x - (1000000*(first:ℝ)/c.φ + 1000000*primePart c j x +
        bias c u j)| ≤ 12000000000 := by
    have he' : 2000000000 ≤ U := by exact_mod_cast (hb.trans he.le)
    refine ⟨hB he' j hj ha,hC k hk j hj ha x hb ?_ ?_⟩
    · exact (Nat.cast_le.mpr (limits c u t).1).trans hs
    · exact he.trans_le (Nat.cast_le.mpr (limits c u (t+1)).2)
  constructor
  · intro j hj ha x hb he
    by_cases h : x < A
    · exact hpre.upper j hj ha x hb h
    have hs := le_of_not_gt h
    have he' := he.trans_le (Nat.cast_le.mpr (low_le_high c u (t+1)))
    obtain ⟨bg,box⟩ := env j hj ha x hb hs he'
    apply upper_sound hc ha0 hs (v:=r' j) (θ:=primePart c j x) _ box bg.2
    apply le_trans _ (h₁.upper j hj)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply logSum_mono
    apply early_slice hc
    exact (Nat.floor_lt (by linarith : 0 ≤ x)).mpr he
  · intro j hj ha x hb he
    by_cases h : x < c.high u t
    · exact hpre.lower j hj ha x hb h
    have hs := le_of_not_gt h
    have hs' := (Nat.cast_le.mpr (low_le_high c u t)).trans hs
    obtain ⟨bg,box⟩ := env j hj ha x hb hs' he
    apply lower_sound hc hu0 hs' he.le (v:=l j) (θ:=primePart c j x) _ box bg.1
    apply le_trans (h₀.lower j hj)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact logSum_mono (late_slice hc (Nat.le_floor hs))

theorem next_valid (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    {st : State} (h : Valid c k t st) :
    Valid c k (t+1) (next c.φ c.ones c.heads c.flag (c.corr (offset k))
      (c.low (offset k) t) (c.high (offset k) (t+1))
      (tiles c.w c.d (tally c (offset k) t)) st) := by
  intro hok
  rw [next_spec] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨l,r,hl,hr,hacc⟩,hpre⟩ := h hok.1
  let u := offset k
  let l' := bumpL c u t l
  let r' := bumpH c u t r
  have hacc' : Accurate c u (t+1) l' r' := hacc.step hc hk
  constructor
  · refine ⟨l',r',?_,?_,hacc'⟩
    · rw [hl]
      exact tile_count_mul _ _ _ _ _
    · rw [hr]
      exact tile_count_mul _ _ _ _ _
  · refine step_checked hc hC hk hacc hacc' ?_ hpre
    intro hU j hj ha
    have hcov := hok.2
    rw [hl,hr,tile_count_mul] at hcov
    have hup := high_ceiling hk
    have hA := ((low_le_high c u t).trans (limits _ _ _).2).trans hup
    have hU' := (limits c u (t+1)).2.trans hup
    exact cover_ok (l:=l) (r:=r') hc hk hA hU' hU
      (fun _ hi => (hacc.bounded hk hi).1) (fun _ hi => (hacc'.bounded hk hi).2) hcov hj ha

theorem series_succ (c : Cfg) (u z mask modulus ones heads flag corr : Nat)
    (st : State) (t : Nat) :
    series c u z mask modulus ones heads flag corr st (t+1) =
    next c.φ ones heads flag corr (c.low u t) (c.high u (t+1))
      (counts c.h mask modulus z t) (series c u z mask modulus ones heads flag corr st t) := by
  change (match series c u z mask modulus ones heads flag corr st t with
    | ⟨p,q,r⟩ => force (counts c.h mask modulus z t) fun w =>
      force (c.low u t) fun A => force (c.high u (t+1)) fun U =>
        next c.φ ones heads flag corr A U w ⟨p,q,r⟩) = _
  cases series c u z mask modulus ones heads flag corr st t
  simp only [force_eq]

theorem applySheet_ok (hc : Sound c) (hC : Correction c) (hk : k < 1272)
    {xs : List (Nat × Nat)} (hx : Bands k xs)
    {st : State} (h : Valid c k 0 st) :
    Valid c k c.rows (applySheet c (offset k) xs st) := by
  simp only [applySheet,force_eq]
  generalize c.rows = t
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [series_succ,counts_ok hc hx]
    exact next_valid hc hC hk ih

theorem Valid.advance (hc : Sound c) {st : State} (h : Valid c k c.rows st) :
    Valid c (k+1) 0 st := by
  intro hok
  obtain ⟨⟨l,r,hl,hr,hacc⟩,hpre⟩ := h hok
  refine ⟨⟨l,r,hl,hr,hacc.advance hc⟩,?_⟩
  rw [(edge_eq hc _).1,(edge_eq hc _).2] at hpre
  have he : offset (k+1) = offset k+Width := by
    rw [offset,offset,Nat.add_mul,one_mul,add_assoc]
  simpa [Cfg.low,Cfg.high,he] using hpre

theorem Valid.start (c : Cfg) : Valid c 0 0 ⟨0,0,true⟩ := by
  intro _
  refine ⟨⟨fun _ => 0,fun _ => 0,by simp [tiles],by simp [tiles], Accurate.start _⟩,?_⟩
  constructor <;> intro j hj ha x hx hu <;>
    norm_num [Cfg.low,Cfg.high,offset] at hu <;> linarith

def FullSheets : Nat → List (List (Nat × Nat)) → Prop
  | _,[] => True
  | k,x::xs => Bands k x ∧ FullSheets (k+1) xs

theorem history_valid (hc : Sound c) (hC : Correction c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272)
    {st : State} (h : Valid c k 0 st) :
    Valid c (k+xs.length) 0 (history c k xs st) := by
  induction xs generalizing k st with
  | nil => exact h
  | cons x xs ih =>
    rw [history_cons,List.length_cons,show k+(xs.length+1) = k+1+xs.length by omega]
    rw [List.length_cons] at hk
    rw [FullSheets] at hx
    exact ih hx.2 (by omega) ((applySheet_ok hc hC (by omega) hx.1 h).advance hc)

theorem run_chunk (hc : Sound c) (hC : Correction c) {xs : List (List (Nat × Nat))}
    (hx : FullSheets k xs) (hk : k+xs.length ≤ 1272)
    {st : State} (h : Valid c k 0 st) (a : Final (cached c k xs st)) :
    Valid c (k+xs.length) 0 a.out := by
  rw [← a.eq,cached_eq]
  exact history_valid hc hC hx hk h
end
end G018Wheel
#print axioms G018Wheel.run_chunk
