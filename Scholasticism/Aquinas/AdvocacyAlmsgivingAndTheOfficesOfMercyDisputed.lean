import Scholasticism.Aquinas.CompetenceTestimonyAndFactualErrorDisputed
import Scholasticism.Aquinas.JusticeAndAdvocates

namespace Aquinas.AdvocacyAlmsgivingAndTheOfficesOfMercyDisputed

/-- II-II.71.1, arg. 1. The objection argues from the duty toward an enemy’s burdened animal in Exodus 23 to the case of a poor person’s just cause. The comparative premise carries the inference. -/
theorem the_comparison_in_exodus_uses_the_greater_need_of_a_person_whose_just_cause_is_oppressed
    {C : Type}
    (assistanceDue : C → Prop)
    (burdenedAnimal poorLitigant : C)
    (exodus : assistanceDue burdenedAnimal)
    (greaterNeed : assistanceDue burdenedAnimal → assistanceDue poorLitigant) :
    assistanceDue poorLitigant := greaterNeed exodus

/-- II-II.71.1, arg. 2. Gregory asks those able to speak to the rich to intercede for the poor, reading the talents in Matthew 25 as gifts entrusted for fruitful use. -/
theorem gregorys_reading_of_the_talents_makes_the_power_of_advocacy_a_good_to_be_used_for_others
    {P : Type}
    (canIntercede entrustedGift owesFaithfulUse : P → Prop)
    (advocate : P)
    (skill : canIntercede advocate)
    (gregory : ∀ p, canIntercede p → entrustedGift p)
    (matthew : ∀ p, entrustedGift p → owesFaithfulUse p) :
    owesFaithfulUse advocate := matthew advocate (gregory advocate skill)

/-- II-II.71.1, arg. 3. The objection holds that a poor party whose cause is oppressed supplies the occasion on which the affirmative precept binds. -/
theorem an_affirmative_precept_generates_a_particular_duty_only_when_its_relevant_occasion_arises
    {C : Type}
    (oppressed appropriateOccasion duty : C → Prop)
    (caseInPoint : C)
    (oppression : oppressed caseInPoint)
    (occasion : ∀ c, oppressed c → appropriateOccasion c)
    (affirmativePrecept : ∀ c, appropriateOccasion c → duty c) :
    duty caseInPoint := affirmativePrecept caseInPoint (occasion caseInPoint oppression)

/-- II-II.71.1, s. c.. The contrary cites aid with food to distinguish possessing a capacity from being obliged to exercise it on every occasion. -/
theorem the_contrarys_comparison_with_food_rules_out_a_universal_duty_for_every_person_able_to_help
    {C : Type}
    (couldAssist personallyBound : C → Prop)
    (alternativeProvider : C)
    (capacity : couldAssist alternativeProvider)
    (otherHelp : ¬ personallyBound alternativeProvider) :
    ¬ (∀ c, couldAssist c → personallyBound c) := fun h => otherHelp (h alternativeProvider capacity)

/-- II-II.71.1, ad 1. Aquinas reads the Exodus example as one in which help must come from those present. The earlier conjunction of real need, lack of alternatives and ability then gives the duty. -/
theorem the_passing_traveler_in_exodus_supplies_a_case_of_unmet_need_with_help_at_hand
    {C : Type}
    (vulnerable noOtherHelp canAssist duty : C → Prop)
    (presentCase : C)
    (need : vulnerable presentCase)
    (gap : noOtherHelp presentCase)
    (ability : canAssist presentCase)
    (mercy : ∀ c, vulnerable c → noOtherHelp c → canAssist c → duty c) :
    duty presentCase := Aquinas.JusticeAndAdvocates.the_affirmative_duty_of_advocacy_depends_on_unmet_need vulnerable noOtherHelp canAssist duty presentCase need gap ability mercy

/-- II-II.71.1, ad 2. The reply qualifies Gregory’s reading of the talents by place, time and other circumstances. A real gift can have a use for which the present occasion is unsuitable. -/
theorem the_duty_to_use_a_talent_faithfully_does_not_require_every_possible_use_at_every_moment
    {C : Type}
    (usesGift appropriate currentlyOwed : C → Prop)
    (opportunity : C)
    (talent : usesGift opportunity)
    (timing : ¬ appropriate opportunity)
    (occasion : ∀ c, currentlyOwed c → appropriate c) :
    usesGift opportunity ∧ ¬ currentlyOwed opportunity := ⟨talent, fun h => timing (occasion opportunity h)⟩

/-- II-II.71.1, ad 3. The reply restricts the personally binding precept to the kind of need defined in the body. A needy person with another provider distinguishes the broader and narrower descriptions. -/
theorem a_need_met_by_another_person_does_not_satisfy_the_condition_of_having_no_help_available
    {C : Type}
    (needy alternativeHelp personallyOwed : C → Prop)
    (caseInPoint : C)
    (need : needy caseInPoint)
    (provision : alternativeHelp caseInPoint)
    (limit : ∀ c, personallyOwed c → ¬ alternativeHelp c) :
    needy caseInPoint ∧ ¬ personallyOwed caseInPoint := ⟨need, fun h => limit caseInPoint h provision⟩

/-- II-II.71.2, arg. 1. The objector reasons from advocacy’s character as a work of mercy to the absence of any personal impediment, requiring a general availability premise. -/
theorem the_argument_from_mercy_needs_an_assumption_that_every_person_can_perform_each_work_of_mercy
    {A : Type}
    (workOfMercy openToAll : A → Prop)
    (advocacy : A)
    (kind : workOfMercy advocacy)
    (universalAccess : ∀ a, workOfMercy a → openToAll a) :
    openToAll advocacy := universalAccess advocacy kind

/-- II-II.71.2, arg. 2. The objection considers devotion to religious duties and culpable wrongdoing as contrary grounds. The two grounds may share a consequence without becoming identical. -/
theorem different_reasons_for_exclusion_can_coincide_in_the_same_procedural_result
    {G : Type}
    (excludesFromOffice : G → Prop)
    (higherObligation personalFault : G)
    (contrast : higherObligation ≠ personalFault)
    (obligation : excludesFromOffice higherObligation)
    (disqualification : excludesFromOffice personalFault) :
    ∃ x y, x ≠ y ∧ excludesFromOffice x ∧ excludesFromOffice y := ⟨higherObligation, personalFault, contrast, obligation, disqualification⟩

/-- II-II.71.2, arg. 3. The objection treats self-love and love of neighbor as grounds for transferring a procedural permission from one kind of representation to the other. -/
theorem the_objection_from_love_of_neighbor_requires_every_permission_to_represent_oneself_to_transfer_to_representation_of_others
    {P : Type}
    (selfRepresentation representsOthers : P → Prop)
    (party : P)
    (first : selfRepresentation party)
    (extension : ∀ p, selfRepresentation p → representsOthers p) :
    representsOthers party := extension party first

/-- II-II.71.2, s. c.. The contrary invokes a canonical collection as evidence that its historical law restricted some parties from appearing as advocates. -/
theorem the_cited_canonical_collection_reports_historical_exclusions_from_the_office_of_advocate
    {P : Type}
    (namedInCanon eligibleInCitedRule : P → Prop)
    (historicalParty : P)
    (text : namedInCanon historicalParty)
    (ruleAsCited : ∀ p, namedInCanon p → ¬ eligibleInCitedRule p) :
    ∃ p, ¬ eligibleInCitedRule p := ⟨historicalParty, ruleAsCited historicalParty text⟩

/-- II-II.71.2, ad 1. Aquinas illustrates the limit with counsel and teaching. Ability in a particular matter is independently needed for competent help in that matter. -/
theorem a_duty_of_mercy_does_not_equip_a_person_to_teach_a_subject_they_do_not_know
    {P S : Type}
    (knows canTeachCompetently : P → S → Prop)
    (teacher : P)
    (subject : S)
    (unlearned : ¬ knows teacher subject)
    (competence : ∀ p s, canTeachCompetently p s → knows p s) :
    ¬ canTeachCompetently teacher subject := fun h => unlearned (competence teacher subject h)

/-- II-II.71.2, ad 2. The reply likens the two grounds of historical unfitness to excess and defect relative to a mean. A numerical illustration establishes only the form of that comparison. -/
theorem an_interval_can_be_missed_from_below_or_above_without_identifying_the_two_causes
    (low mean high : Nat)
    (below : low < mean)
    (above : mean < high) :
    low ≠ mean ∧ high ≠ mean ∧ low ≠ high := by omega

/-- II-II.71.2, ad 3. The reply compares a personal need with the availability of another representative. The relevant need is indexed to the person concerned. -/
theorem one_partys_own_necessity_and_anothers_available_alternative_can_ground_different_permissions
    {P : Type}
    (alternativeProvider : P → Prop)
    (self neighbor : P)
    (ownNeed : ¬ alternativeProvider self)
    (otherHelp : alternativeProvider neighbor) :
    self ≠ neighbor := fun h => ownNeed (h.symm ▸ otherHelp)

end Aquinas.AdvocacyAlmsgivingAndTheOfficesOfMercyDisputed
