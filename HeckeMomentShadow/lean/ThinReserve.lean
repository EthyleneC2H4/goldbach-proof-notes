import ThinTraffic

/-!
Uniformly bounded coefficient representations and disjoint averaging.
Only real vector spaces are needed.
Original derivation and formalization assisted by OpenAI GPT-6 and Codex.
-/

namespace G018Thin
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p q n i r j m k X L W b u v : ℕ} {x : ℕ → ℝ} {c : ℝ}
variable {S T B A P V U : Finset ℕ} {F G : ℕ → Finset ℕ}

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {f : ℕ → E} {a d : ℕ → ℝ} {y z : E} {s t : ℝ}

def mix (P : Finset ℕ) (f : ℕ → E) (a : ℕ → ℝ) := ∑ p ∈ P, a p • f p

def marked (A : Finset ℕ) (t : ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ q ∉ A, a q = 0) ∧ ∀ q, |a q| ≤ t

def can (P A : Finset ℕ) (f : ℕ → E) (t : ℝ) (y : E) :=
  ∃ a, marked A t a ∧ mix P f a = y

lemma mix_add (P : Finset ℕ) (f : ℕ → E) (a d : ℕ → ℝ) :
    mix P f (fun q => a q + d q) = mix P f a + mix P f d := by
  simp only [mix,add_smul,sum_add_distrib]

lemma mix_scale (P : Finset ℕ) (f : ℕ → E) (a : ℕ → ℝ) (s : ℝ) :
    mix P f (fun q => s*a q) = s • mix P f a := by
  simp only [mix,mul_smul,Finset.smul_sum]

lemma mix_sub (P : Finset ℕ) (f : ℕ → E) (a d : ℕ → ℝ) :
    mix P f (fun q => a q - d q) = mix P f a - mix P f d := by
  simp only [mix,sub_smul,sum_sub_distrib]

lemma mix_extend (ha : ∀ q ∉ A, a q = 0) (hp : A ⊆ P) (f : ℕ → E) :
    mix P f a = mix A f a := by
  exact (sum_subset hp (f:=fun q => a q • f q) (fun q _ hq => by rw [ha q hq,zero_smul])).symm

lemma can.up (h : can P A f t y) (hu : A ⊆ U) (ht : t ≤ s) : can P U f s y := by
  obtain ⟨a,⟨ha,hb⟩,hg⟩ := h
  exact ⟨a,⟨fun q hq => ha q (fun h => hq (hu h)),fun q => (hb q).trans ht⟩,hg⟩

lemma can.add (h : can P A f t y) (h' : can P A f s z) : can P A f (t+s) (y+z) := by
  obtain ⟨a,⟨ha,hb⟩,hg⟩ := h
  obtain ⟨d,⟨hd,he⟩,hh⟩ := h'
  refine ⟨fun q => a q + d q,⟨fun q hq => by dsimp only;rw [ha q hq,hd q hq,add_zero],
    fun q => (abs_add_le ..).trans (add_le_add (hb q) (he q))⟩,?_⟩
  rw [mix_add,hg,hh]

lemma can.scale (h : can P A f t y) (s : ℝ) : can P A f (|s| * t) (s • y) := by
  obtain ⟨a,⟨ha,hb⟩,hg⟩ := h
  refine ⟨fun q => s*a q,⟨fun q hq => by dsimp only;rw [ha q hq,mul_zero],fun q => ?_⟩,?_⟩
  · dsimp only;rw [abs_mul];exact mul_le_mul_of_nonneg_left (hb q) (abs_nonneg _)
  rw [mix_scale,hg]

lemma can.parallel (h : can P A f t y) (h' : can P B f t z) (hd : Disjoint A B) :
    can P (A ∪ B) f t (y+z) := by
  obtain ⟨a,⟨ha,hb⟩,hg⟩ := h
  obtain ⟨d,⟨hd',he⟩,hh⟩ := h'
  refine ⟨fun q => a q + d q,⟨?_,?_⟩,?_⟩
  · intro q hq
    dsimp only; rw [ha q (fun h => hq (mem_union_left _ h)),hd' q (fun h => hq (mem_union_right _ h)),add_zero]
  · intro q
    dsimp only
    by_cases hq : q ∈ A
    · rw [hd' q (disjoint_left.mp hd hq),add_zero];exact hb q
    rw [ha q hq,zero_add];exact he q
  rw [mix_add,hg,hh]

lemma can_zero (P A : Finset ℕ) (f : ℕ → E) (ht : 0 ≤ t) : can P A f t 0 :=
  ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simpa⟩,by simp [mix]⟩

lemma can_sum {g : ℕ → E} (h : ∀ i ∈ S, can P A f t (g i)) :
    can P A f (S.card*t) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using can_zero P A f (show (0:ℝ) ≤ 0 from le_rfl)
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ t]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma can_pool (ht : 0 ≤ t) (hd : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (F i) (F j))
    (h : ∀ i < m, can P (F i) f t y) : can P (pool m F) f t ((m:ℝ) • y) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    exact can_zero _ _ _ ht
  | succ m ih =>
    have hv := ih (fun i hi j hj => hd i (by omega) j (by omega))
      (fun i hi => h i (by omega))
    have hu : pool (m+1) F = F m ∪ pool m F := by
      ext q
      simp only [pool_iff,mem_union]
      constructor
      · rintro ⟨i,hi,hi'⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hh
        · exact Or.inl hi'
        exact Or.inr ⟨i,hh,hi'⟩
      rintro (he|⟨i,hi,he⟩)
      · exact ⟨m,by omega,he⟩
      exact ⟨i,by omega,he⟩
    have hg : Disjoint (F m) (pool m F) := by
      apply disjoint_left.mpr
      intro q hq hh
      obtain ⟨i,hi,hh'⟩ := pool_iff.mp hh
      exact disjoint_left.mp (hd m (by omega) i (by omega) (by omega)) hq hh'
    rw [hu,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
    exact (h m (by omega)).parallel hv hg

lemma can_average (hm : 0 < m) (ht : 0 ≤ t) (hd : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (F i) (F j))
    (h : ∀ i < m, can P (F i) f t y) : can P (pool m F) f (t/m) y := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hv := (can_pool ht hd h).scale (m:ℝ)⁻¹
  rwa [abs_of_pos (inv_pos.mpr hm'),inv_smul_smul₀ hm'.ne',mul_comm,← div_eq_mul_inv] at hv

def central (n : ℕ) := (Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
def sites (X : ℕ) := (Icc 2 (2*X)).filter Nat.Prime
abbrev Tag := Fin 30 × Bool

def tag (X p : ℕ) : Tag :=
  (⟨p % 30,Nat.mod_lt p (by decide)⟩,decide (3*p ≤ 2*X))

def slice (X : ℕ) (a : Tag) (i : ℕ) :=
  (central (X+i)).filter (fun p => tag X p = a)

abbrev Vec (r : ℕ) := Fin 30 × Fin r → ℝ

def feat (x : ℕ → ℝ) (r p : ℕ) : Vec r :=
  fun t => if p % 30 = t.1.val then Real.log p * x p ^ (t.2.val) else 0

lemma central_le (hp : p ∈ central n) : 2 ≤ p ∧ 3*p ≤ 2*n ∧ n ≤ 3*p := by
  obtain ⟨hh,hq⟩ := mem_filter.mp hp
  obtain ⟨_,_⟩ := mem_Icc.mp hh
  exact ⟨hq.two_le,by omega,by omega⟩

lemma slice_sub (X i : ℕ) (a : Tag) : slice X a i ⊆ central (X+i) := filter_subset .. 

lemma central_sub (hi : i ≤ X) : central (X+i) ⊆ sites X := by
  intro p hp
  obtain ⟨h₀,h₁,_⟩ := central_le hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀,by omega⟩,(mem_filter.mp hp).2⟩

lemma slice_nest (X : ℕ) (a : Tag) :
    (∀ i < X, slice X a i ⊆ slice X a (i+1)) ∨
    (∀ i < X, slice X a (i+1) ⊆ slice X a i) := by
  rcases a with ⟨a,b⟩
  cases b
  · left
    intro i hi p hp
    obtain ⟨hh,he⟩ := mem_filter.mp hp
    have hg : ¬3*p ≤ 2*X := by simpa [tag] using congrArg Prod.snd he
    have hm := central_le hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(mem_filter.mp hh).2⟩,he⟩
  right
  intro i hi p hp
  obtain ⟨hh,he⟩ := mem_filter.mp hp
  have hg : 3*p ≤ 2*X := by simpa [tag] using congrArg Prod.snd he
  have hm := central_le hh
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(mem_filter.mp hh).2⟩,he⟩

lemma log_ratio (hp : p ∈ central n) (hq : q ∈ central n) :
    0 < Real.log (q:ℝ) ∧ |Real.log (p:ℝ)/Real.log (q:ℝ)| ≤ 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := central_le hp
  obtain ⟨h₄,h₅,h₆⟩ := central_le hq
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hh := Real.log_pos hq'
  refine ⟨hh,?_⟩
  rw [abs_of_pos (div_pos (Real.log_pos hp') hh),div_le_iff₀ hh]
  have hle : (p:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast (show p ≤ q^2 from
    le_trans (show p ≤ 2*q by omega) (by nlinarith))
  have := Real.log_le_log (by linarith) hle
  simpa only [Real.log_pow,Nat.cast_ofNat] using this

lemma blend.feat_can {a : Tag} (hb : blend x r p B) (hp : p ∈ slice X a i)
    (hu : B ⊆ slice X a i) :
    can (central (X+i)) B (feat x r) 4 (feat x r p) := by
  obtain ⟨g,hg,he⟩ := hb
  let h := fun q => if q ∈ B then g q * (Real.log p/Real.log q) else 0
  have ha (q) (hq : q ∉ B) : h q = 0 := by simp [h,hq]
  have hm := slice_sub X i a
  have hx (q) (hq : q ∈ B) : h q = g q * (Real.log p/Real.log q) := by simp [h,hq]
  refine ⟨h,⟨ha,?_⟩,?_⟩
  · intro q
    by_cases hq : q ∈ B
    · rw [hx q hq,abs_mul]
      exact (mul_le_mul (hg q hq) (log_ratio (hm hp) (hm (hu hq))).2
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    norm_num [ha q hq]
  rw [mix_extend ha (hu.trans hm)]
  funext z
  obtain ⟨u,j⟩ := z
  rw [mix,Finset.sum_apply]
  have hk (q) (hq : q ∈ B) : q % 30 = p % 30 :=
    congrArg (fun w : Tag => w.1.val) ((mem_filter.mp (hu hq)).2.trans (mem_filter.mp hp).2.symm)
  by_cases hz : p % 30 = u.val
  · have hv (q) (hq : q ∈ B) : (h q • feat x r q) (u,j) =
        Real.log p * (g q * x q^j.val) := by
      have hn := (log_ratio (hm hp) (hm (hu hq))).1.ne'
      simp only [Pi.smul_apply,feat,smul_eq_mul,hk q hq,hz,↓reduceIte,hx q hq]
      field_simp
    rw [sum_congr rfl hv,← mul_sum,he j.val j.isLt]
    simp [feat,hz]
  have hv (q) (hq : q ∈ B) : (h q • feat x r q) (u,j) = 0 := by
    simp [feat,hk q hq,hz]
  rw [sum_eq_zero hv];simp [feat,hz]

def reserve (P H : Finset ℕ) (f : ℕ → E) (m : ℕ) :=
  H ⊆ P ∧ ∀ p ∈ P, p ∉ H → can P H f (4/m) (f p)

lemma store.feat_can {a : Tag} (hb : store x r m (slice X a i) A) (hm : 0 < m)
    (hp : p ∈ slice X a i) (hn : p ∉ A) :
    can (central (X+i)) A (feat x r) (4/m) (feat x r p) := by
  obtain ⟨F,hf,hg,rfl⟩ := hb
  exact can_average hm (by norm_num) hf.2
    (fun j hj => (hg p hp hn j hj).feat_can hp (hf.1 j hj).1)

lemma families (hs : mesh x c W (sites X)) (r : ℕ) (hm : 0 < m) :
    ∃ H : ℕ → Finset ℕ,
      (∀ i ≤ X, reserve (central (X+i)) (H i) (feat x r) m ∧ (H i).card ≤ 60*(m*r)) ∧
      flux H X ≤ 60*((r+W*r*r)*m) := by
  have hs' (a : Tag) (i : ℕ) (hi : i ≤ X) : mesh x c W (slice X a i) :=
    hs.restrict ((slice_sub ..).trans (central_sub hi))
  choose h hh hv using (fun a => nested r m (hs' a) (slice_nest X a))
  let H := fun i => univ.biUnion (fun a => h a i)
  have ht : (univ : Finset Tag).card = 60 := by simp [Tag]
  refine ⟨H,?_,?_⟩
  · intro i hi
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨a,_,hp⟩ := mem_biUnion.mp hp
      exact slice_sub _ _ _ ((hh a i hi).incl hp)
    · intro p hp hn
      let a := tag X p
      have hu : h a i ⊆ H i := fun q hq => mem_biUnion.mpr ⟨a,mem_univ _,hq⟩
      have hg : p ∈ slice X a i := mem_filter.mpr ⟨hp,rfl⟩
      exact ((hh a i hi).feat_can hm hg (fun hs => hn (hu hs))).up hu le_rfl
    apply card_biUnion_le.trans
    exact (sum_le_sum (s:=univ) (fun a _ => (hh a i hi).size)).trans (by simp [ht])
  exact (flux_biunion univ h X).trans ((sum_le_sum (fun a _ => hv a)).trans (by simp [ht]))
#print axioms G018Thin.can_sum
#print axioms G018Thin.can_pool
#print axioms G018Thin.slice_nest
#print axioms G018Thin.blend.feat_can
#print axioms G018Thin.families

end
end G018Thin
