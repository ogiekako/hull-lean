import JoinedReduction
import GuessOracle
namespace Hull

/-- Both families use the same fixed-length guess and one integer CBP query. -/
theorem perimeter_guess (f : Family) : Guess intCBP (problem .translation .perimeter f) :=
  Guess.pre (perimeter_to_finite f)
    (Guess.post Difference.guess_rows Difference.Joined.joined_to_intCBP)

theorem perimeter_oracle (h : OracleNP posSLP intCBP) (f : Family) :
    OracleNP posSLP (problem .translation .perimeter f) :=
  Guess.oracle (perimeter_guess f) h

theorem cbp_characterization (h : OracleNP posSLP intCBP) (a : Problem) :
    OracleNP posSLP a ↔ Guess intCBP a :=
  ⟨oracleNP_to_guess_intCBP,fun g => Guess.oracle g h⟩

end Hull
#print axioms Hull.perimeter_guess
#print axioms Hull.perimeter_oracle
#print axioms Hull.cbp_characterization
