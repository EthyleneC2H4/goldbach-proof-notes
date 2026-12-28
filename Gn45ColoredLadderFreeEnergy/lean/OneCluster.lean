import DiscToPan
import RealRootedWindow
import Gn45LadderCubicBound
import Gn45LadderSingularProduct
import Gn45NearbyPrimeSum
import LadderExplicitCount

/-!
The three GN45 assertions hold off a common set. On the same complement
one also gets the quantified Pan inequalities for sufficiently large n.
The size bound and the simultaneous Pan estimate use Dirichlet GRH.
This file does not prove any of the four assertions at every center.
OpenAI GPT-6 with Codex.
-/
namespace G018Cluster
open Filter G018RealRoots
open scoped Classical

theorem three (n : ℕ) (hn : 65536 ≤ n) (he : Even n) (h : ¬fringe n) :
    G018Transfer.good n ∧ G018Disc.OK n ∧ realTest n ∧
    1.315*(n:ℝ) ≤ (G018Transfer.A n:ℝ)*G018Transfer.L n := by
  have hd : ¬G018Joint.danger n := fun hh => h (covers hh)
  obtain ⟨hl,hp,_⟩ := G018Joint.safe hn he hd
  have hw : goodWindow n := Classical.byContradiction (fun hu => h ⟨hn,he,hu⟩)
  exact ⟨hl,G018Disc.off_set hn he hd,holds hw he,hp⟩

theorem common (h : G018Pan.Line) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((badSet X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ᶠ n : ℕ in atTop, Even n → ¬fringe n →
      G018Transfer.good n ∧ G018Disc.OK n ∧ realTest n ∧
      1.315*(n:ℝ) ≤ (G018Transfer.A n:ℝ)*G018Transfer.L n ∧
      ∀ δ : ℝ, σ ≤ δ →
        2 * G018Pan.target n δ ≤ G018Pan.refMain (G018Pan.cut δ n) n -
          Goldbach.SingleN.panT (G018Pan.cut δ n) n) := by
  refine ⟨fun _ he => bound h he,?_⟩
  intro σ hs
  filter_upwards [eventually_ge_atTop 65536,G018Joint.uniform h hs] with n hn hu he hh
  obtain ⟨ha,hb,hc,hd⟩ := three n hn he hh
  exact ⟨ha,hb,hc,hd,(hu he (fun he' => hh (covers he'))).2.2⟩

theorem reduction (h : G018Pan.Line)
    (hc : ∀ᶠ n : ℕ in atTop, G018Joint.danger n → G018Disc.finiteTest n) :
    G018Pan.W := by
  apply G018Disc.eventual_disc_to_pan h
  filter_upwards [eventually_ge_atTop 65536,hc] with n hn ht he
  by_cases hd : G018Joint.danger n
  · exact (G018Disc.exact_test (by omega)).mpr (ht hd)
  exact G018Disc.off_set hn he hd

end G018Cluster
#print axioms G018Cluster.three
#print axioms G018Cluster.common
#print axioms G018Cluster.reduction
