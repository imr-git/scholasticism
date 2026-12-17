import Scholasticism.Aquinas.IncontinenceAndDeliberation

namespace Aquinas.ClemencyAndMeekness

/-- II-II.157.1, co.. Meekness directly moderates inner anger, and clemency directly moderates the external penalty. -/
theorem meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes
    {V O E : Type}
    (proximateObject : V → O)
    (contributesTo : V → E → Prop)
    (meekness clemency : V)
    (outcome : E)
    (objects : proximateObject meekness ≠ proximateObject clemency)
    (effects : contributesTo meekness outcome ∧ contributesTo clemency outcome) :
    ∃ e, contributesTo meekness e ∧ contributesTo clemency e ∧ meekness ≠ clemency := ⟨outcome, effects.1, effects.2, fun h => objects (congrArg proximateObject h)⟩

/-- II-II.157.2, co.. Aquinas classifies both clemency and meekness by distinguishing reasoned moderation from bare diminution. -/
theorem diminution_is_virtuous_when_it_tracks_right_reason
    {A : Type}
    (fitsReason rightlyModerates commendable : A → Prop)
    (mitigation : A)
    (measure : fitsReason mitigation)
    (moderation : ∀ a, fitsReason a → rightlyModerates a)
    (virtue : ∀ a, rightlyModerates a → commendable a) :
    commendable mitigation := virtue mitigation (moderation mitigation measure)

/-- II-II.157.3, co.. Difference in immediate matter allows a shared form of restraint and hence an allied relation. -/
theorem virtues_concerning_penalty_and_anger_can_share_temperances_mode
    {V : Type}
    (moderatesImpetus alliedToTemperance : V → Prop)
    (clemency meekness : V)
    (external : moderatesImpetus clemency)
    (internal : moderatesImpetus meekness)
    (alliance : ∀ v, moderatesImpetus v → alliedToTemperance v) :
    alliedToTemperance clemency ∧ alliedToTemperance meekness := ⟨alliance clemency external, alliance meekness internal⟩

/-- II-II.157.4, co.. Clemency’s proximity to charity in averting another’s harm does not identify it with virtues directly uniting one to the good. -/
theorem removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply
    {V : Type}
    (avertsHarm directlyUnitesToHighestGood highestSimply : V → Prop)
    (clemency : V)
    (remedy : avertsHarm clemency)
    (indirect : ¬ directlyUnitesToHighestGood clemency)
    (ranking : ∀ v, highestSimply v → directlyUnitesToHighestGood v) :
    ∃ v, avertsHarm v ∧ ¬ highestSimply v := ⟨clemency, remedy, fun h => indirect (ranking clemency h)⟩

end Aquinas.ClemencyAndMeekness
