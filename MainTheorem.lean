import PerimeterGuess
import PerimeterReduction
namespace Hull

theorem classification_of_reductions
    (area : Reduces etr (problem .translation .area .convex))
    (square : Reduces etr Cuts.squarePacking)
    (lower : ∀ a, Guess intCBP a → Reduces a (problem .translation .perimeter .convex))
    (upper : OracleNP posSLP intCBP) : Classification :=
  classification_remaining.mpr ⟨area,fun c => square.trans (square_to_rigid c .convex),
    fun a h => lower a (oracleNP_to_guess_intCBP h),perimeter_oracle upper .simple⟩

end Hull
#print axioms Hull.classification_of_reductions
