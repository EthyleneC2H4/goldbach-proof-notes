import Mathlib

/- The multiplicity identity is due to Wang, Zhu and Song, arXiv:2612.04863.
   See Goldbach1745928/OccupationMultiplicity.lean, labelledOccupationFactors_card,
   at WestriverOfJLU/goldbach-1745928 commit 70e18424dccaf9bf10046fb1056d89d5220acc25.
   This proof uses fixed list lengths to recover all five blocks. -/

private theorem fiveBlockCard (xs : List ℕ) (hn : xs.Nodup) (classify : ℕ → Fin 5) :
    let parts := fun i : Fin 5 => xs.filter (fun x => classify x == i)
    let choices := Fintype.piFinset (fun i => (parts i).permutations.toFinset)
    let labels := xs.map classify
    (choices.image (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)).card =
      ([labels.count 0, labels.count 1, labels.count 2, labels.count 3, labels.count 4].map
        Nat.factorial).prod := by
  intro parts choices labels
  have fixedLength {f : Fin 5 → List ℕ} (hf : f ∈ choices) (i : Fin 5) :
      (f i).length = (parts i).length := by
    have perm : (f i).Perm (parts i) :=
      List.mem_permutations.mp (List.mem_toFinset.mp (Fintype.mem_piFinset.mp hf i))
    exact perm.length_eq
  have recover : Set.InjOn (fun f : Fin 5 → List ℕ => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)
      (choices : Set (Fin 5 → List ℕ)) := by
    intro f hf g hg he
    have same (i : Fin 5) : (f i).length = (g i).length :=
      (fixedLength hf i).trans (fixedLength hg i).symm
    change f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0 = g 4 ++ g 3 ++ g 2 ++ g 1 ++ g 0 at he
    simp only [List.append_assoc] at he
    obtain ⟨h4, tail3⟩ := List.append_inj he (same 4)
    obtain ⟨h3, tail2⟩ := List.append_inj tail3 (same 3)
    obtain ⟨h2, tail1⟩ := List.append_inj tail2 (same 2)
    obtain ⟨h1, h0⟩ := List.append_inj tail1 (same 1)
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have countPart (i : Fin 5) :
      (parts i).permutations.toFinset.card = (labels.count i).factorial := by
    have hparts : (parts i).Nodup := hn.filter _
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hparts), List.length_permutations]
    dsimp only [labels, parts]
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [Finset.card_image_of_injOn recover]
  dsimp only [choices]
  rw [Fintype.card_piFinset, Fin.prod_univ_five]
  simp only [countPart, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem Conjectures.Goldbach.PortWangSquarefreeOccupationFactorialCount : (by
  classical
  exact
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
        if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
        else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
        else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
        else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
        else 4
    let factorClasses : ℕ → ℕ → List (Fin 5) := fun N m =>
      m.primeFactorsList.map (factorClass N)
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := factorClasses N m
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let occupancyFactors : ℕ → ℕ → Fin 5 → List ℕ := fun N m i =>
      m.primeFactorsList.filter (fun q => factorClass N q == i)
    let arrangements : ℕ → ℕ → Finset (Fin 5 → List ℕ) := fun N m =>
      Fintype.piFinset (fun i => (occupancyFactors N m i).permutations.toFinset)
    let labelled : ℕ → ℕ → Finset (List ℕ) := fun N m =>
      (arrangements N m).image (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)
    show Prop from
      ∀ N m : ℕ, Squarefree m → (labelled N m).card = ((occupation N m).map Nat.factorial).prod) := by
  classical
  intro factorClass factorClasses occupation occupancyFactors arrangements labelled
  exact fun (N m : ℕ) (hm : Squarefree m) =>
    fiveBlockCard m.primeFactorsList hm.nodup_primeFactorsList (factorClass N)
