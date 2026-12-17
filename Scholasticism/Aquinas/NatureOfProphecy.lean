import Scholasticism.Aquinas.PreceptsOfTemperance

namespace Aquinas.NatureOfProphecy

/-- II-II.171.1, co.. Aquinas orders knowing, announcing and confirming by treating the sign as evidence for an announcement whose content was disclosed. -/
theorem a_confirming_sign_supports_an_announcement_of_something_known
    {S U P : Type}
    (confirms : S → U → Prop)
    (announces : U → P → Prop)
    (disclosed : P → Prop)
    (sign : S)
    (speech : U)
    (truth : P)
    (evidence : confirms sign speech)
    (content : announces speech truth)
    (propheticOrigin : ∀ p, announces speech p → disclosed p) :
    ∃ u, confirms sign u ∧ announces u truth ∧ disclosed truth := ⟨speech, evidence, content, propheticOrigin truth content⟩

/-- II-II.171.2, co.. Judgment withdrawn in a later episode denies the continued availability that Aquinas requires of a habit of prophecy. -/
theorem intermittent_illumination_fails_the_condition_for_a_standing_habit
    {T : Type}
    (illumined : T → Prop)
    (permanent : Prop)
    (first later : T)
    (receipt : illumined first)
    (withdrawal : ¬ illumined later)
    (persistence : permanent → ∀ t, illumined t) :
    (∃ t, illumined t) ∧ ¬ permanent := ⟨⟨first, receipt⟩, fun h => withdrawal (persistence h later)⟩

/-- II-II.171.3, co.. The temporal range follows from the divine light’s reach, which includes some present things beyond ordinary human cognition. -/
theorem a_hidden_present_truth_can_fall_under_prophetic_disclosure
    {P : Type}
    (present accessibleToDivineLight canBeRevealed future : P → Prop)
    (hidden : P)
    (timeOfClaim : present hidden)
    (timeDistinction : ∀ p, present p → ¬ future p)
    (source : accessibleToDivineLight hidden)
    (reach : ∀ p, accessibleToDivineLight p → canBeRevealed p) :
    ¬ (∀ p, canBeRevealed p → future p) := fun h => timeDistinction hidden timeOfClaim (h hidden (reach hidden source))

/-- II-II.171.4, co.. A selective disclosure can make one claim known while another claim known to the same teacher remains undisclosed and unknown. -/
theorem receiving_one_disclosure_does_not_give_all_the_contents_of_its_source
    {P : Type}
    (knownToTeacher disclosed knownFromRevelation : P → Prop)
    (one another : P)
    (received : disclosed one)
    (absent : ¬ disclosed another)
    (withinSource : knownToTeacher another)
    (acquisition : ∀ p, knownFromRevelation p ↔ disclosed p) :
    knownFromRevelation one ∧ ¬ (∀ p, knownToTeacher p → knownFromRevelation p) := ⟨(acquisition one).2 received, fun h => absent ((acquisition another).1 (h another withinSource))⟩

/-- II-II.171.5, co.. The prophet can identify the divine origin of express revelation while failing to recognize the source of an impulse. -/
theorem certainty_about_explicit_revelation_need_not_extend_to_every_impulse
    {E : Type}
    (explicit knowsOrigin impulse : E → Prop)
    (message movement : E)
    (revelation : explicit message)
    (certitude : ∀ e, explicit e → knowsOrigin e)
    (prompting : impulse movement)
    (unrecognized : ¬ knowsOrigin movement) :
    knowsOrigin message ∧ ¬ (∀ e, impulse e → knowsOrigin e) := ⟨certitude message revelation, fun h => unrecognized (h movement prompting)⟩

/-- II-II.171.6, co.. Aquinas extends the argument from divine veracity to the content received and faithfully announced by the prophet. -/
theorem a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching
    {P G : Type}
    (prophetic taught trueOf : P → Prop)
    (ground : P → G)
    (firstTruth : G)
    (transmission : ∀ p, prophetic p → taught p)
    (origin : ∀ p, taught p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p) :
    ∀ p, ¬ trueOf p → ¬ prophetic p := Aquinas.ObjectOfFaith.faith_excludes_false prophetic trueOf ground firstTruth (fun p h => origin p (transmission p h)) veracity

end Aquinas.NatureOfProphecy
