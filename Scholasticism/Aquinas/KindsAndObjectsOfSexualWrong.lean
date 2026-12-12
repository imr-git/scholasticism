import Scholasticism.Aquinas.DesireAndMoralOrder

namespace Aquinas.KindsAndObjectsOfSexualWrong

/-- II-II.154.1, co.. The article distinguishes variation of incidental circumstances from a change in the object under which the act is chosen. -/
theorem a_difference_in_circumstance_need_not_be_a_difference_in_moral_species
    {A O K : Type}
    (formalObject : A → O)
    (kind : A → K)
    (differentCircumstance : A → A → Prop)
    (first second : A)
    (circumstance : differentCircumstance first second)
    (objectSame : formalObject first = formalObject second)
    (specification : ∀ a c, formalObject a = formalObject c → kind a = kind c) :
    differentCircumstance first second ∧ kind first = kind second := ⟨circumstance, specification first second objectSame⟩

/-- II-II.154.2, co.. Aquinas invokes the good of upbringing and the difference between ordinary cases and an exception when defending his marriage premise. -/
theorem provision_in_one_case_does_not_establish_a_universal_institutional_guarantee
    {P : Type}
    (outsideMarriage adequateProvision : P → Prop)
    (provided unprovided : P)
    (exceptions : outsideMarriage provided ∧ adequateProvision provided)
    (ordinaryRisk : outsideMarriage unprovided ∧ ¬ adequateProvision unprovided) :
    (∃ p, outsideMarriage p ∧ adequateProvision p) ∧ ¬ (∀ p, outsideMarriage p → adequateProvision p) := ⟨⟨provided, exceptions⟩, fun h => ordinaryRisk.2 (h unprovided ordinaryRisk.1)⟩

/-- II-II.154.3, co.. Aquinas ranks offenses against property, the child to be born, and an existing human life by the goods he holds are at stake. -/
theorem rankings_by_kind_depend_on_the_order_of_the_goods_harmed
    {A : Type}
    (graverByObject : A → A → Prop)
    (propertyWrong sexualWrong homicide : A)
    (firstComparison : graverByObject sexualWrong propertyWrong)
    (secondComparison : graverByObject homicide sexualWrong)
    (transitive : ∀ a b c, graverByObject a b → graverByObject b c → graverByObject a c) :
    graverByObject homicide propertyWrong := transitive homicide sexualWrong propertyWrong secondComparison firstComparison

/-- II-II.154.4, co.. Customary or necessary gestures provide cases in which an outward act does not entail the lustful intention at issue. -/
theorem a_gesture_in_itself_can_have_an_innocent_social_purpose
    {A : Type}
    (outwardGesture fittingSocialEnd lustfulIntention : A → Prop)
    (greeting : A)
    (gesture : outwardGesture greeting)
    (occasion : fittingSocialEnd greeting)
    (endOfAct : ¬ lustfulIntention greeting) :
    ∃ a, outwardGesture a ∧ fittingSocialEnd a ∧ ¬ lustfulIntention a := ⟨greeting, gesture, occasion, endOfAct⟩

/-- II-II.154.5, co.. Aquinas distinguishes an involuntary bodily event from a possible earlier culpable choice. -/
theorem absence_of_free_judgment_in_sleep_blocks_attribution_of_the_sleeping_event_itself
    {A : Type}
    (sleepingEvent hasFreeJudgment culpableInItself : A → Prop)
    (event : A)
    (sleep : sleepingEvent event)
    (judgmentAbsent : ∀ a, sleepingEvent a → ¬ hasFreeJudgment a)
    (agency : ∀ a, culpableInItself a → hasFreeJudgment a) :
    ¬ culpableInItself event := fun h => judgmentAbsent event sleep (agency event h)

/-- II-II.154.6, co.. Aquinas’s category depends on the guardianship and marriage arrangements presupposed in the text. -/
theorem a_historical_social_condition_enters_the_authors_definition_of_stuprum
    {A : Type}
    (withinGuardianship includesSocialInjury authorsStuprum : A → Prop)
    (act : A)
    (custody : withinGuardianship act)
    (addedWrong : includesSocialInjury act)
    (classification : ∀ a, withinGuardianship a → includesSocialInjury a → authorsStuprum a) :
    authorsStuprum act := classification act custody addedWrong

/-- Two independent features of Aquinas's historical legal vocabulary in article 7. -/
structure CaseFeatures where
  forcibleTaking : Bool
  guardedStatusViolation : Bool

/-- II-II.154.7, co. Aquinas’s raptus and stuprum are modeled through two independent conditions, exhibiting their intersection and both differences. -/
theorem the_two_historical_categories_overlap_without_being_identical :
    (∃ x : CaseFeatures, x.forcibleTaking = true ∧ x.guardedStatusViolation = true) ∧
    (∃ x : CaseFeatures, x.forcibleTaking = true ∧ x.guardedStatusViolation = false) ∧
    (∃ x : CaseFeatures, x.forcibleTaking = false ∧ x.guardedStatusViolation = true) :=
  ⟨⟨⟨true, true⟩, rfl, rfl⟩, ⟨⟨true, false⟩, rfl, rfl⟩, ⟨⟨false, true⟩, rfl, rfl⟩⟩

/-- II-II.154.8, co.. Aquinas identifies an additional wrong beyond that common to the other cases in his classification. -/
theorem adultery_includes_the_violation_of_an_existing_marital_bond
    {A : Type}
    (adulterous intrudesOnMarriage additionalRelationalWrong : A → Prop)
    (act : A)
    (caseOfAdultery : adulterous act)
    (marriage : ∀ a, adulterous a → intrudesOnMarriage a)
    (debt : ∀ a, intrudesOnMarriage a → additionalRelationalWrong a) :
    additionalRelationalWrong act := debt act (marriage act caseOfAdultery)

/-- II-II.154.9, co.. The argument for a distinct category of incest appeals among other grounds to existing obligations within a family. -/
theorem kinship_can_supply_an_additional_ground_for_an_obligation_of_reverence
    {P : Type}
    (closeKin owesFamilyReverence : P → Prop)
    (standingDebt : P → Prop)
    (relative : P)
    (kinship : closeKin relative)
    (piety : ∀ p, closeKin p → owesFamilyReverence p)
    (obligation : ∀ p, owesFamilyReverence p → standingDebt p) :
    standingDebt relative := obligation relative (piety relative kinship)

/-- II-II.154.10, co.. The moral act can be specified under two grounds when a breach of chastity also violates something dedicated to divine worship. -/
theorem violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect
    {A : Type}
    (breachOfChastity violatesDedication sacrilegious : A → Prop)
    (act : A)
    (chastity : breachOfChastity act)
    (dedication : violatesDedication act)
    (sacred : ∀ a, violatesDedication a → sacrilegious a) :
    ∃ a, breachOfChastity a ∧ sacrilegious a := ⟨act, chastity, sacred act dedication⟩

/-- II-II.154.11, co.. Aquinas distinguishes a generic breach in his account of sexual morality from a subclass defined by the additional teleological premise he calls natural order. -/
theorem the_additional_natural_order_predicate_narrows_a_theological_classification
    {A : Type}
    (contraryToRationalOrder violatesGenerativeOrder classifiedInSubclass : A → Prop)
    (ordinaryCase : A)
    (generic : contraryToRationalOrder ordinaryCase)
    (narrower : ¬ violatesGenerativeOrder ordinaryCase)
    (condition : ∀ a, classifiedInSubclass a → violatesGenerativeOrder a) :
    ∃ a, contraryToRationalOrder a ∧ ¬ classifiedInSubclass a := ⟨ordinaryCase, generic, fun h => narrower (condition ordinaryCase h)⟩

/-- II-II.154.12, co.. The selected deduction isolates the article’s prior claim that corrupting a presupposed principle ranks above a failure in what depends on it. -/
theorem the_authors_ranking_depends_on_a_priority_assigned_to_principles
    {A : Type}
    (violatesPrinciple underminesDependentOrder : A → Prop)
    (higherOnPrincipleCriterion : A → Prop)
    (caseInQuestion : A)
    (premise : violatesPrinciple caseInQuestion)
    (dependence : ∀ a, violatesPrinciple a → underminesDependentOrder a)
    (priority : ∀ a, underminesDependentOrder a → higherOnPrincipleCriterion a) :
    higherOnPrincipleCriterion caseInQuestion := priority caseInQuestion (dependence caseInQuestion premise)

end Aquinas.KindsAndObjectsOfSexualWrong
