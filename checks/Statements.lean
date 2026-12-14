import PentagonCode

open SampleCompression.Pentagon Filter
open scoped Topology

#print Occurs
#print joinClass
#print Realizes
#print Sample
#print Scheme
#print UCS
#print Shatters

-- Independent type ascriptions keep the target fixed when the proof changes.
example (m : ℕ) : Scheme m (2*m+1) := upper m
example (m : ℕ) : 2*m ≤ UCS m ∧ UCS m ≤ 2*m+1 := joined_bounds m
example (m : ℕ) :
    (∃ D : Message m, Shatters D ∧ D.card = 2*m) ∧
    (∀ D : Message m, Shatters D → D.card ≤ 2*m) := vc_exact m
example : Tendsto (fun m : ℕ => (UCS m : ℝ) / m) atTop (𝓝 2) := joined_limit
example : ¬∃ L : ℝ, 2 < L ∧ Tendsto (fun m : ℕ => (UCS m : ℝ) / m) atTop (𝓝 L) :=
  strict_conjecture_false

#print axioms correct
#print axioms block
#print axioms local_all
#print axioms full_mark
#print axioms nonfull_mark
#print axioms dense_good
#print axioms single_plus
#print axioms hard
#print axioms cover_all
#print axioms upper
#print axioms shatter_budget
#print axioms vc_exact
#print axioms joined_bounds
#print axioms joined_limit
#print axioms strict_conjecture_false
