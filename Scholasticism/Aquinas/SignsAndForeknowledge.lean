import Scholasticism.Aquinas.IdolatryAndHonor

namespace Aquinas.SignsAndForeknowledge

/-- A forecast using only the observation must agree wherever the observation agrees. -/
def determinedBy {W S : Type} (observation : W → S) (outcome : W → Bool) : Prop :=
  ∃ forecast : S → Bool, ∀ w, forecast (observation w) = outcome w

/-- II-II.95.1, co. A pair of possibilities with the same observable cause and different outcomes defeats certain inference from that observation alone. -/
theorem one_unchanged_observation_cannot_determine_two_opposite_futures
    {W S : Type} (observation : W → S) (outcome : W → Bool) (first second : W)
    (same : observation first = observation second) (different : outcome first ≠ outcome second) :
    ¬ determinedBy observation outcome := by
  rintro ⟨forecast, accurate⟩
  exact different ((accurate first).symm.trans ((congrArg forecast same).trans (accurate second)))

/-- II-II.95.2, co.. Aquinas’s classification of divination adds a theological premise connecting vain attempts at foreknowledge with superstition. -/
theorem claiming_foreknowledge_without_a_sufficient_ground_fits_the_account_of_vain_inquiry
    {A : Type}
    (seeksBeyondEvidence vainInquiry superstitious : A → Prop)
    (attempt : A)
    (overreach : seeksBeyondEvidence attempt)
    (vain : ∀ a, seeksBeyondEvidence a → vainInquiry a)
    (theologicalClass : ∀ a, vainInquiry a → superstitious a) :
    superstitious attempt := theologicalClass attempt (vain attempt overreach)

/-- II-II.95.3, co.. Two varieties without explicit invocation are observation of a preexisting event and deliberately producing a sign for consultation. -/
theorem an_omen_and_a_lot_are_distinguished_by_the_production_of_the_sign
    {A : Type}
    (explicitlyInvokes producedForConsultation : A → Prop)
    (omen lot : A)
    (observed : ¬ producedForConsultation omen)
    (produced : producedForConsultation lot)
    (tacit : ¬ explicitlyInvokes omen ∧ ¬ explicitlyInvokes lot) :
    omen ≠ lot ∧ ¬ explicitlyInvokes omen ∧ ¬ explicitlyInvokes lot := ⟨fun h => observed (h.symm ▸ produced), tacit⟩

/-- II-II.95.4, co.. Aquinas reads Christ’s silencing of a truthful adversary in Luke 4 as illustrating the difference between assent to a sentence and reliance on its source. -/
theorem a_true_utterance_does_not_by_itself_make_a_source_trustworthy
    {S : Type}
    (uttersTruth aimsAtHarm trustworthyGuide : S → Prop)
    (speaker : S)
    (truth : uttersTruth speaker)
    (endOfSpeech : aimsAtHarm speaker)
    (exclusion : ∀ s, aimsAtHarm s → ¬ trustworthyGuide s) :
    ¬ (∀ s, uttersTruth s → trustworthyGuide s) := fun h => exclusion speaker endOfSpeech (h speaker truth)

/-- II-II.95.5, co. The earlier result about one observation and two outcomes applies to the article’s contrast between celestial observations and free acts. -/
theorem the_same_heavens_do_not_determine_opposite_free_choices
    {W S : Type} (sky : W → S) (choice : W → Bool) (first second : W)
    (sameSky : sky first = sky second) (freeAlternatives : choice first ≠ choice second) :
    ¬ determinedBy sky choice :=
  one_unchanged_observation_cannot_determine_two_opposite_futures sky choice first second sameSky freeAlternatives

/-- II-II.95.6, co.. The dream can affect the person’s subsequent deliberation and thereby contribute to the action later reported as its fulfillment. -/
theorem a_dream_can_help_cause_a_later_action
    {D A : Type}
    (prompts influences : D → A → Prop)
    (undertakenBecause : D → A → Prop)
    (dream : D)
    (act : A)
    (motive : prompts dream act)
    (reflection : ∀ d a, prompts d a → influences d a)
    (promptedAction : ∀ d a, influences d a → undertakenBecause d a) :
    undertakenBecause dream act := promptedAction dream act (reflection dream act motive)

/-- II-II.95.7, co.. An observed animal movement need not produce a later weather event if both arise from the same atmospheric condition. -/
theorem a_common_cause_can_make_an_animals_behavior_a_sign
    {E : Type}
    (causedBy : E → E → Prop)
    (birdMovement comingWeather airCondition : E)
    (behavior : causedBy birdMovement airCondition)
    (weather : causedBy comingWeather airCondition)
    (noProduction : ¬ causedBy comingWeather birdMovement) :
    (∃ cause, causedBy birdMovement cause ∧ causedBy comingWeather cause) ∧ ¬ causedBy comingWeather birdMovement := ⟨⟨airCondition, behavior, weather⟩, noProduction⟩

/-- II-II.95.8, co.. Augustine’s equal-need example motivates the use of a lot to assign an indivisible benefit independently of pretension to foreknowledge. -/
theorem allocation_by_lot_need_not_claim_to_predict_the_future
    {A : Type}
    (equalClaimAllocation lawful predictsFuture : A → Prop)
    (lottery : A)
    (tie : equalClaimAllocation lottery)
    (fair : ∀ a, equalClaimAllocation a → lawful a)
    (distributive : ¬ predictsFuture lottery) :
    ∃ a, lawful a ∧ ¬ predictsFuture a := ⟨lottery, fair lottery tie, distributive⟩

end Aquinas.SignsAndForeknowledge
