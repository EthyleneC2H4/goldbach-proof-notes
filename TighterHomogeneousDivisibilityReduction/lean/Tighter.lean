import Conjectures.LonelyRunner.HomogeneousDivisibilityReduction

example : (by
  classical
  exact
    let Row : ℕ → Type := fun n => Fin n → ℤ
    let dot : (n : ℕ) → Row n → Row n → ℤ := fun n h x => ∑ j, h j * x j
    let rat : (n : ℕ) → Row n → (Fin n → ℚ) := fun n h j => (h j : ℚ)
    let ordered : (n : ℕ) → Row n → Prop := fun n x =>
      (∀ j, 0 < x j) ∧ ∀ j k, j ≤ k → x j ≤ x k
    let closure : (n m : ℕ) → (Fin m → Row n) → (Fin m → Row n) →
        Fin m → (Fin n → ℚ) → Prop :=
      fun n m ds ls i f => ∀ U : Submodule ℚ (Fin n → ℚ),
        rat n (ds i) ∈ U →
        (∀ j, rat n (ds j) ∈ U → rat n (ls j) ∈ U) → f ∈ U
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (f : Row n),
      closure n m ds ls i (rat n f) →
      ∃ C : ℕ, 0 < C ∧ ∀ x : Row n,
        (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
        dot n (ds i) x ∣ (C : ℤ) * dot n f x) ∧
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (k : Fin n) (f : Row n),
      (∀ j, 0 ≤ ds i j) → 0 < ds i k →
      (∀ j, k < j → ds i j = 0 ∧ f j = 0) →
      closure n m ds ls i (rat n f) →
      (¬ ∃ c : ℚ, rat n f = fun j => c * rat n (ds i) j) →
      ∃ C : ℕ, 0 < C ∧
        (∀ x : Row n, ordered n x →
          (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
          ∃ q : ℤ, q.natAbs ≤ C * (∑ j, (f j).natAbs) ∧
            (C : ℤ) * dot n f x = q * dot n (ds i) x) ∧
        (∀ q : ℤ, ∃ j, (C : ℤ) * f j - q * ds i j ≠ 0)) ∧
    (∀ (n l : ℕ) (zero pos : List (Row n))
        (gRows : Fin l → List (Row n)) (num : Fin l → Row n) (tag : Fin l → Bool),
      0 < n →
      let g : List (Row n) → Row n → ℕ := fun rows x =>
        (rows.map (fun h => (dot n h x).natAbs)).foldl Nat.gcd 0
      let holds : Row n → Prop := fun x =>
        (∀ j, 0 < x j) ∧ (∀ h ∈ zero, dot n h x = 0) ∧ (∀ h ∈ pos, 0 < dot n h x) ∧
        (∀ i, (((g (gRows i) x : ℤ) ∣ dot n (num i) x) ↔ tag i = true))
      ∃ (s : ℕ) (d m : Fin s → ℕ)
        (ds ls : (j : Fin s) → Fin (m j) → Row (d j))
        (last : (j : Fin s) → Fin (m j) → Fin (d j))
        (out : (j : Fin s) → Fin n → Row (d j)),
        let eval : (j : Fin s) → Row (d j) → Row n :=
          fun j y i => dot (d j) (out j i) y
        let term : (j : Fin s) → Row (d j) → Prop :=
          fun j y => ordered (d j) y ∧
            ∀ i, dot (d j) (ds j i) y ∣ dot (d j) (ls j i) y
        (∀ j, 0 < d j ∧ d j ≤ n + ∑ i, (2 * (gRows i).length + 2)) ∧
        (∀ j, ∀ y : Row (d j), ordered (d j) y →
          (∀ i, 0 < dot (d j) (out j i) y) ∧
          (∀ h ∈ zero, dot n h (eval j y) = 0) ∧
          (∀ h ∈ pos, 0 < dot n h (eval j y))) ∧
        (∀ j i, (∀ k, 0 ≤ ds j i k ∧ 0 ≤ ls j i k) ∧
          0 < ds j i (last j i) ∧ (∃ k, 0 < ls j i k) ∧
          (∀ k, last j i < k → ds j i k = 0) ∧
          (∀ f : Fin (d j) → ℚ,
            closure (d j) (m j) (ds j) (ls j) i f →
            (∀ k, last j i < k → f k = 0) →
            ∃ c : ℚ, f = fun k => c * rat (d j) (ds j i) k)) ∧
        (∀ x : Row n, holds x →
          ∃ (j : Fin s) (y : Row (d j)) (C : ℕ), 0 < C ∧ term j y ∧
            ∀ i, eval j y i = (C : ℤ) * x i) ∧
        (∀ (j : Fin s) (y : Row (d j)), term j y → holds (eval j y)))) := Conjectures.LonelyRunner.HomogeneousDivisibilityReduction
#print axioms Conjectures.LonelyRunner.HomogeneousDivisibilityReduction

namespace HomogeneousRows
open Finset
open scoped Classical
noncomputable section
variable {n l : ℕ}

def tight (r : Fin l → List (Row n)) := n + ∑ i, ((r i).length + 2)

lemma exact_size (r : Fin l → List (Row n)) :
    Fintype.card (AllSlots r) = tight r := by
  simp only [AllSlots,Slot,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,tight]

lemma tight_family (zero pos : List (Row n)) (r : Fin l → List (Row n))
    (b : Fin l → Row n) (flag : Fin l → Bool) (hn : 0 < n) :
    ∃ F : Finset (Branch n),
      (∀ t ∈ F, sound (tight r) (baseOK zero pos) (target zero pos r b flag) t) ∧
      ∀ x, target zero pos r b flag x → ∃ t ∈ F, represents t x := by
  classical
  let m := Fintype.card (AllSlots r)
  let e : AllSlots r ≃ Fin m := Fintype.equivFin _
  let A := fun (j : Fin m) (i : Fin n) => axis (e (.inl i)) j
  let w := fun (i : Fin l) (j : Slot (r i)) => e (.inr ⟨i,j⟩)
  have recover (z : Row m) (i : Fin n) : act A z i = z (e (.inl i)) :=
    axis_eval (e (.inl i)) z
  let P := baseOK zero pos
  let Q := target zero pos r b flag
  let test (i : Fin l) (z : Row m) :=
    certificate (r i) (b i) (flag i) (act A z) (fun j => z (w i j))
  have ht (i) : basic (test i) := cert_basic A (r i) (b i) (flag i) (w i)
  obtain ⟨T,E,hs,he⟩ := basic_all ht
  let T' := fun z => P (act A z) ∧ T z
  have hst : Stable T' := stable_and (base_stable A zero pos) hs
  have hnz (z) (hz : T' z) : z ≠ 0 := by
    intro hz0
    have hpos := hz.1.1 ⟨0,hn⟩
    simp [hz0,act] at hpos
  have hsound (z) (hz : T' z) (hrel : checks E z) : Q (act A z) := by
    refine ⟨hz.1.1,hz.1.2.1,hz.1.2.2,fun i => ?_⟩
    exact (cert_iff ..).mpr ⟨_, ((he z).mpr ⟨hz.2,hrel⟩) i⟩
  have htop : Module.finrank ℚ (⊤ : Submodule ℚ (Vec m)) ≤ m := by
    simp [finrank_top, Vec]
  obtain ⟨F,hF⟩ := reduction (tight r) P Q m (exact_size r).le m A ⊤ T' E
    htop hst hnz (fun _ h => h.1) hsound
  refine ⟨F.filter (sound (tight r) P Q),fun t ht => (mem_filter.mp ht).2,?_⟩
  intro x hx
  choose u hu using fun i => (cert_iff (r i) (b i) (flag i) x).mp (hx.2.2.2 i)
  let data : AllSlots r → ℤ := Sum.elim x (fun s => u s.1 s.2)
  let z : Row m := fun j => data (e.symm j)
  have ha : act A z = x := by
    funext j
    rw [recover]
    simp [z,data]
  have htest (i) : test i z := by
    have heq : (fun j => z (w i j)) = u i := by
      funext j
      simp [z,w,data]
    unfold test
    rw [heq,ha]
    exact hu i
  obtain ⟨hz,hrel⟩ := (he z).mp htest
  have hz' : T' z := ⟨by rw [ha]; exact ⟨hx.1,hx.2.1,hx.2.2.1⟩,hz⟩
  obtain ⟨t,ht,hvalid,hw⟩ := hF z ⟨hz',by trivial,hrel⟩
  rw [ha] at hw
  exact ⟨t,mem_filter.mpr ⟨ht,hvalid⟩,hw⟩


end
end HomogeneousRows
open HomogeneousRows

theorem TighterHomogeneousDivisibilityReduction : (by
  classical
  exact
    let Row : ℕ → Type := fun n => Fin n → ℤ
    let dot : (n : ℕ) → Row n → Row n → ℤ := fun n h x => ∑ j, h j * x j
    let rat : (n : ℕ) → Row n → (Fin n → ℚ) := fun n h j => (h j : ℚ)
    let ordered : (n : ℕ) → Row n → Prop := fun n x =>
      (∀ j, 0 < x j) ∧ ∀ j k, j ≤ k → x j ≤ x k
    let closure : (n m : ℕ) → (Fin m → Row n) → (Fin m → Row n) →
        Fin m → (Fin n → ℚ) → Prop :=
      fun n m ds ls i f => ∀ U : Submodule ℚ (Fin n → ℚ),
        rat n (ds i) ∈ U →
        (∀ j, rat n (ds j) ∈ U → rat n (ls j) ∈ U) → f ∈ U
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (f : Row n),
      closure n m ds ls i (rat n f) →
      ∃ C : ℕ, 0 < C ∧ ∀ x : Row n,
        (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
        dot n (ds i) x ∣ (C : ℤ) * dot n f x) ∧
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (k : Fin n) (f : Row n),
      (∀ j, 0 ≤ ds i j) → 0 < ds i k →
      (∀ j, k < j → ds i j = 0 ∧ f j = 0) →
      closure n m ds ls i (rat n f) →
      (¬ ∃ c : ℚ, rat n f = fun j => c * rat n (ds i) j) →
      ∃ C : ℕ, 0 < C ∧
        (∀ x : Row n, ordered n x →
          (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
          ∃ q : ℤ, q.natAbs ≤ C * (∑ j, (f j).natAbs) ∧
            (C : ℤ) * dot n f x = q * dot n (ds i) x) ∧
        (∀ q : ℤ, ∃ j, (C : ℤ) * f j - q * ds i j ≠ 0)) ∧
    (∀ (n l : ℕ) (zero pos : List (Row n))
        (gRows : Fin l → List (Row n)) (num : Fin l → Row n) (tag : Fin l → Bool),
      0 < n →
      let g : List (Row n) → Row n → ℕ := fun rows x =>
        (rows.map (fun h => (dot n h x).natAbs)).foldl Nat.gcd 0
      let holds : Row n → Prop := fun x =>
        (∀ j, 0 < x j) ∧ (∀ h ∈ zero, dot n h x = 0) ∧ (∀ h ∈ pos, 0 < dot n h x) ∧
        (∀ i, (((g (gRows i) x : ℤ) ∣ dot n (num i) x) ↔ tag i = true))
      ∃ (s : ℕ) (d m : Fin s → ℕ)
        (ds ls : (j : Fin s) → Fin (m j) → Row (d j))
        (last : (j : Fin s) → Fin (m j) → Fin (d j))
        (out : (j : Fin s) → Fin n → Row (d j)),
        let eval : (j : Fin s) → Row (d j) → Row n :=
          fun j y i => dot (d j) (out j i) y
        let term : (j : Fin s) → Row (d j) → Prop :=
          fun j y => ordered (d j) y ∧
            ∀ i, dot (d j) (ds j i) y ∣ dot (d j) (ls j i) y
        (∀ j, 0 < d j ∧ d j ≤ n + ∑ i, ((gRows i).length + 2)) ∧
        (∀ j, ∀ y : Row (d j), ordered (d j) y →
          (∀ i, 0 < dot (d j) (out j i) y) ∧
          (∀ h ∈ zero, dot n h (eval j y) = 0) ∧
          (∀ h ∈ pos, 0 < dot n h (eval j y))) ∧
        (∀ j i, (∀ k, 0 ≤ ds j i k ∧ 0 ≤ ls j i k) ∧
          0 < ds j i (last j i) ∧ (∃ k, 0 < ls j i k) ∧
          (∀ k, last j i < k → ds j i k = 0) ∧
          (∀ f : Fin (d j) → ℚ,
            closure (d j) (m j) (ds j) (ls j) i f →
            (∀ k, last j i < k → f k = 0) →
            ∃ c : ℚ, f = fun k => c * rat (d j) (ds j i) k)) ∧
        (∀ x : Row n, holds x →
          ∃ (j : Fin s) (y : Row (d j)) (C : ℕ), 0 < C ∧ term j y ∧
            ∀ i, eval j y i = (C : ℤ) * x i) ∧
        (∀ (j : Fin s) (y : Row (d j)), term j y → holds (eval j y)))) := by
  classical
  intro Row₀ dot₀ rat₀ ord₀ closure₀
  refine ⟨?_,?_,?_⟩
  · intro n m ds ls i f hc
    exact multiplier ds ls i f hc
  · intro n m ds ls i k f ha hk he hc hne
    exact quotientBound ds ls i k f ha hk he hc hne
  intro n l zero pos gRows num tag hn g holds
  obtain ⟨F,hF,hx⟩ := tight_family zero pos gRows num tag hn
  let e := F.equivFin.symm
  let t := fun i => (e i).val
  refine ⟨F.card,fun i => (t i).d,fun i => (t i).m,fun i => (t i).ds,
    fun i => (t i).ls,fun i => (t i).last,fun i => outMat (t i).rays,?_⟩
  intro eval test
  have valid (j) := hF (t j) (e j).property
  refine ⟨fun j => (valid j).1, fun j => (valid j).2.1,
    fun j => (valid j).2.2.1, ?_, fun j => (valid j).2.2.2⟩
  intro x h
  obtain ⟨u,hu,hw⟩ := hx x h
  obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
  have ht : t j = u := congrArg Subtype.val hj
  rw [← ht] at hw
  obtain ⟨y,C,hC,hterm,he⟩ := hw
  exact ⟨j,y,C,hC,hterm,fun i => congrFun he i⟩

#print axioms TighterHomogeneousDivisibilityReduction
