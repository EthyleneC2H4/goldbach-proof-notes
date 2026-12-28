import Conjectures.Goldbach.BmorPsiPerQSmall.Intervals
import Conjectures.Goldbach.BmorPsiPerQSmall.H10240Results
import Conjectures.Goldbach.BmorPsiPerQSmall.H13312Results
import Conjectures.Goldbach.BmorPsiPerQSmall.H14336Results
import Conjectures.Goldbach.BmorPsiPerQSmall.H19456Results
import Conjectures.Goldbach.BmorPsiPerQSmall.H24576Results

namespace G018Concat
open High1042Glue

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem upper_band : LargeOdd := by
  intro q a n hq hu ho ha hc h1 h2
  have byCases : q = 53 ∨ q = 55 ∨ q = 57 ∨ q = 59 ∨ q = 61 ∨ q = 63 ∨ q = 65 ∨ q = 67 ∨ q = 69 ∨ q = 71 ∨ q = 73 ∨ q = 75 ∨ q = 77 ∨ q = 79 ∨ q = 81 ∨ q = 83 ∨ q = 85 ∨ q = 87 ∨ q = 89 ∨ q = 91 ∨ q = 93 ∨ q = 95 ∨ q = 97 ∨ q = 99 ∨ q = 101 ∨ q = 103 ∨ q = 105 := by
    rw [Nat.odd_iff] at ho
    omega
  rcases byCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact le_trans (le_of_eq (add_zero _).symm) (high53 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high55 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high57 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high59 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high61 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high63 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high65 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high67 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high69 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high71 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high73 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high75 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high77 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high79 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high81 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high83 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high85 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high87 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high89 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high91 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high93 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high95 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high97 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high99 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high101 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high103 a n ha hc h1 h2)
  · exact le_trans (le_of_eq (add_zero _).symm) (high105 a n ha hc h1 h2)

end G018Concat
