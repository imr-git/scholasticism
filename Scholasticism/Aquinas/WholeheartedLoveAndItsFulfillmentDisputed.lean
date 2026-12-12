import Scholasticism.Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed

namespace Aquinas.WholeheartedLoveAndItsFulfillmentDisputed

/-- II-II.44.4, arg. 1. The objection applies the rule concerning the mode of a virtuous act to the wording with the whole heart, assuming the rule covers this kind of mode. -/
theorem the_objection_from_the_mode_of_virtue_treats_wholeheartedness_as_a_mode_supplied_from_outside_charity
    {M : Type}
    (excludedMode underPrecept : M → Prop)
    (wholeheartedness : M)
    (classification : excludedMode wholeheartedness)
    (ruleOfMode : ∀ m, excludedMode m → ¬ underPrecept m) :
    ¬ underPrecept wholeheartedness := ruleOfMode wholeheartedness classification

/-- II-II.44.4, arg. 2. The objector argues from totality as absence of defect, counts a venial fault as interrupting actual reference to God, and treats such an interruption as a mortal breach. -/
theorem the_objection_from_totality_would_make_every_venial_fault_mortal_if_every_interruption_broke_the_precept_in_that_way
    {A : Type}
    (venial interruptsAct mortal : A → Prop)
    (lapse : A)
    (lesser : venial lapse)
    (interruption : ∀ a, venial a → interruptsAct a)
    (strictReading : ∀ a, interruptsAct a → mortal a) :
    venial lapse ∧ mortal lapse := ⟨lesser, strictReading lapse (interruption lapse lesser)⟩

/-- II-II.44.4, arg. 3. The objector identifies wholeness with perfection and places perfection without further distinction among counsels. -/
theorem the_objection_from_counsel_requires_every_sense_of_perfection_to_lie_outside_precept
    {A : Type}
    (perfect aCounselOnly underPrecept : A → Prop)
    (wholeLove : A)
    (whole : perfect wholeLove)
    (assumption : ∀ a, perfect a → aCounselOnly a)
    (exclusion : ∀ a, aCounselOnly a → ¬ underPrecept a) :
    ¬ underPrecept wholeLove := exclusion wholeLove (assumption wholeLove whole)

/-- II-II.44.4, s. c.. The contrary authority supplies the wording of Deuteronomy 6. A qualification explicitly attached to the imperative belongs to the text of the precept. -/
theorem deuteronomy_six_explicitly_qualifies_the_love_command_with_the_whole_heart
    {M : Type}
    (expressedInCommand belongsToPrecept : M → Prop)
    (wholeheartedness : M)
    (deuteronomy : expressedInCommand wholeheartedness)
    (reading : ∀ m, expressedInCommand m → belongsToPrecept m) :
    belongsToPrecept wholeheartedness := reading wholeheartedness deuteronomy

/-- II-II.44.4, ad 1. Aquinas distinguishes an additional mode given by a higher virtue from the mode constitutive of the virtue whose act is in question. -/
theorem a_mode_intrinsic_to_the_act_being_commanded_can_fall_under_that_very_precept
    {A : Type}
    (commandedAsVirtuous hasOwnMode rightlyOrdered : A → Prop)
    (act : A)
    (command : commandedAsVirtuous act)
    (ownVirtue : ∀ a, commandedAsVirtuous a → hasOwnMode a)
    (proportion : ∀ a, hasOwnMode a → rightlyOrdered a) :
    rightlyOrdered act := Aquinas.CharityPrecepts.the_precept_of_a_virtuous_act_includes_its_constitutive_order commandedAsVirtuous hasOwnMode rightlyOrdered act command ownVirtue proportion

/-- II-II.44.4, ad 2. The reply distinguishes actual whole-hearted attention in final beatitude from habitual direction on the way. The prior result about venial impediments rules out inferring loss of habit from interruption. -/
theorem an_interruption_of_actual_love_on_the_way_does_not_by_itself_remove_the_habitual_direction_of_the_heart
    {P : Type}
    (retainsCharity actImpeded lostHabit : P → Prop)
    (pilgrim : P)
    (habit : retainsCharity pilgrim)
    (lapse : actImpeded pilgrim)
    (loss : ∀ p, lostHabit p → ¬ retainsCharity p) :
    ¬ (∀ p, actImpeded p → lostHabit p) := Aquinas.GrowthAndPerfectCharityDisputed.an_obstacle_to_a_particular_act_need_not_destroy_the_habit_already_present retainsCharity actImpeded lostHabit pilgrim habit lapse loss

/-- II-II.44.4, ad 3. Aquinas assigns the counsels an intermediate place, describing voluntary freedom from occupations that impede actual attention. -/
theorem the_perfection_sought_in_the_counsels_can_be_intermediate_between_habitual_rectitude_and_complete_actual_attention
    {S : Type}
    (furtherThan : S → S → Prop)
    (habitual counseled finalState : S)
    (first : furtherThan counseled habitual)
    (second : furtherThan finalState counseled)
    (strictOrder : ∀ x y, furtherThan x y → x ≠ y) :
    counseled ≠ habitual ∧ finalState ≠ counseled := ⟨strictOrder counseled habitual first, strictOrder finalState counseled second⟩

/-- II-II.44.5, arg. 1. The objection rules out the anatomical sense and treats heart as either the soul or something in it, assuming each alternative makes separate naming redundant. -/
theorem the_objection_from_the_spiritual_sense_of_heart_requires_heart_and_soul_to_name_the_same_function
    {T F : Type}
    (namesFunction : T → F)
    (partOf : F → F → Prop)
    (redundantAfter : T → T → Prop)
    (heart soul : T)
    (spiritualAlternatives : namesFunction heart = namesFunction soul ∨ partOf (namesFunction heart) (namesFunction soul))
    (sameName : ∀ x y, namesFunction x = namesFunction y → redundantAfter x y)
    (partAlreadyIncluded : ∀ x y, partOf (namesFunction x) (namesFunction y) → redundantAfter x y) :
    redundantAfter heart soul := spiritualAlternatives.elim (sameName heart soul) (partAlreadyIncluded heart soul)

/-- II-II.44.5, arg. 2. The objection takes the dependence of strength on heart as making its separate naming unnecessary. -/
theorem the_objection_from_strengths_dependence_on_the_heart_requires_dependence_to_make_a_second_term_redundant
    {F : Type}
    (dependsOn redundantAfter : F → F → Prop)
    (strength heart : F)
    (dependence : dependsOn strength heart)
    (redundancyRule : ∀ x y, dependsOn x y → redundantAfter x y) :
    redundantAfter strength heart := redundancyRule strength heart dependence

/-- II-II.44.5, arg. 3. The objection contrasts Matthew’s mention of mind with its omission in Deuteronomy, treating explicit verbal identity as necessary for adequacy. -/
theorem the_objection_from_matthews_additional_term_requires_every_adequate_wording_to_share_the_same_explicit_vocabulary
    {T : Type}
    (namesMind adequate : T → Prop)
    (deuteronomy : T)
    (wording : ¬ namesMind deuteronomy)
    (comparisonRule : ∀ t, adequate t → namesMind t) :
    ¬ adequate deuteronomy := fun h => wording (comparisonRule deuteronomy h)

/-- II-II.44.5, s. c.. The contrary text appeals directly to the authority of Scripture for the form of the command. -/
theorem the_contrary_appeal_to_scripture_treats_the_received_wording_as_authoritative
    {T : Type}
    (scriptural authoritative : T → Prop)
    (commandText : T)
    (textualDatum : scriptural commandText)
    (authority : ∀ t, scriptural t → authoritative t) :
    authoritative commandText := authority commandText textualDatum

inductive Witness where | deuteronomy | matthew | mark | luke deriving DecidableEq
inductive FunctionNamed where | will | lowerAppetite | intellect | exteriorExecution deriving DecidableEq

/-- Aquinas's principal reading of heart, soul, mind and strength. -/
def explicitlyNames : Witness → FunctionNamed → Prop
  | .deuteronomy, f => f ≠ .intellect
  | .matthew, f => f ≠ .exteriorExecution
  | .mark, _ | .luke, _ => True

/-- II-II.44.5, ad arg.. The joint reply rests on Aquinas’s comparison of four texts. In his principal interpretation Deuteronomy mentions heart, soul and strength, Matthew mentions heart, soul and mind, and Mark and Luke express all four after the strength terms are normalized. -/
theorem the_terms_of_deuteronomy_and_matthew_together_cover_the_four_functions_explicit_in_mark_and_luke (f : FunctionNamed) :
    (explicitlyNames .deuteronomy f ∨ explicitlyNames .matthew f) ∧
    (explicitlyNames .mark f ∧ explicitlyNames .luke f) ∧
    (¬ explicitlyNames .deuteronomy .intellect ∧ ¬ explicitlyNames .matthew .exteriorExecution) := by
  cases f <;> simp [explicitlyNames]

/-- II-II.44.6, arg. 1. The objection joins Jerome on the impossibility of an impossible divine precept to the command in Deuteronomy. The proof leaves the mode of fulfillment unspecified. -/
theorem the_objection_from_jerome_and_deuteronomy_concludes_that_a_divine_precept_is_in_some_sense_possible
    {C : Type}
    (divinelyCommanded fulfilable : C → Prop)
    (precept : C)
    (deuteronomy : divinelyCommanded precept)
    (jerome : ∀ c, divinelyCommanded c → fulfilable c) :
    fulfilable precept := jerome precept deuteronomy

/-- II-II.44.6, arg. 2. The objection appeals to First Corinthians and First Timothy on blamelessness and argues against treating every wayfarer’s incomplete fulfillment as mortal fault. -/
theorem pauls_language_about_blamelessness_challenges_equating_every_incomplete_observance_with_mortal_transgression
    {P : Type}
    (livesHere fulfillsPerfectly mortal : P → Prop)
    (believer : P)
    (caseAtIssue : livesHere believer ∧ ¬ mortal believer)
    (impossiblePerfection : ∀ p, livesHere p → ¬ fulfillsPerfectly p) :
    ¬ (∀ p, ¬ fulfillsPerfectly p → mortal p) := fun h => caseAtIssue.2 (h believer (impossiblePerfection believer caseAtIssue.1))

/-- II-II.44.6, arg. 3. The objection reads the luminous command in the Psalm as giving genuine direction and rejects the premise that the guidance would be useless. -/
theorem the_psalms_use_of_an_illuminating_precept_supports_a_possible_direction_of_action
    {C : Type}
    (guidesToSalvation actionable : C → Prop)
    (precept : C)
    (psalm : guidesToSalvation precept)
    (guidance : ∀ c, guidesToSalvation c → actionable c) :
    actionable precept := guidance precept psalm

/-- II-II.44.6, s. c.. Augustine distinguishes the fullness of charity in the homeland from the wayfarer’s continuing need to regulate contrary desires. -/
theorem augustines_requirement_of_an_unimpeded_love_excludes_complete_actual_fulfillment_while_restraint_is_still_needed
    {P : Type}
    (mustStillRestrain perfectlyFulfilled : P → Prop)
    (pilgrim : P)
    (presentLife : mustStillRestrain pilgrim)
    (augustine : ∀ p, perfectlyFulfilled p → ¬ mustStillRestrain p) :
    ¬ perfectlyFulfilled pilgrim := fun h => augustine pilgrim h presentLife

/-- II-II.44.6, ad 1. The reply restricts the first objection to some mode of fulfillment. The proof from the earlier distinction between a mature pilgrim and an arrival at the destination applies. -/
theorem possible_observance_by_a_wayfarer_coexists_with_failure_to_reach_the_final_perfection_already
    {P : Type}
    (fulfillsOnWay hasArrived : P → Prop)
    (pilgrim : P)
    (pilgrimage : fulfillsOnWay pilgrim)
    (ongoing : ¬ hasArrived pilgrim) :
    ¬ (∀ p, fulfillsOnWay p → hasArrived p) := Aquinas.GrowthAndPerfectCharityDisputed.being_a_perfect_wayfarer_is_consistent_with_not_having_arrived_at_the_goal fulfillsOnWay hasArrived pilgrim pilgrimage ongoing

/-- II-II.44.6, ad 2. The reply distinguishes observance measured by remaining in order from attainment of the final result and denies mortal fault for the faithful wayfarer on this ground. -/
theorem remaining_in_the_order_prescribed_can_exclude_blame_even_before_the_intended_end_is_reached
    {P : Type}
    (actsAgainstLove reachesFullness faultyOnThisGround : P → Prop)
    (pilgrim : P)
    (fidelity : ¬ actsAgainstLove pilgrim)
    (ongoing : ¬ reachesFullness pilgrim)
    (blame : ∀ p, faultyOnThisGround p → actsAgainstLove p) :
    ¬ reachesFullness pilgrim ∧ ¬ faultyOnThisGround pilgrim := ⟨ongoing, fun h => fidelity (blame pilgrim h)⟩

/-- II-II.44.6, ad 3. Aquinas uses Augustine’s image of a runner. A precept identifies the destination that makes rational progress possible in the present. -/
theorem knowing_the_destination_can_guide_present_action_before_the_destination_is_attained
    {P : Type}
    (knowsEnd canDirectCourse hasArrived : P → Prop)
    (runner : P)
    (shownByPrecept : knowsEnd runner)
    (guidance : ∀ p, knowsEnd p → canDirectCourse p)
    (ongoing : ¬ hasArrived runner) :
    canDirectCourse runner ∧ ¬ hasArrived runner := ⟨guidance runner shownByPrecept, ongoing⟩

end Aquinas.WholeheartedLoveAndItsFulfillmentDisputed
