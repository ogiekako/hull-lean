import GuessALSTM
open ConnLean

/-!
# The classification from the ALS reduction

Every guessed reduction to the integer CBP factors through `ALS` (`guess_als`), so the lower
bound for the translation perimeter of convex pieces needs only `ALS ≤ HPP^tr[cv]`.
-/

namespace Hull

/-- The classification with the perimeter lower bound reduced to a single reduction from `ALS`. -/
theorem classification_of_als
    (area : Reduces etr (problem .translation .area .convex))
    (square : Reduces etr Cuts.squarePacking)
    (als_hard : Reduces als (problem .translation .perimeter .convex)) :
    Classification :=
  classification_of_lower area square fun _ h => (Lower.guess_als h).trans als_hard

end Hull

#print axioms Hull.classification_of_als
