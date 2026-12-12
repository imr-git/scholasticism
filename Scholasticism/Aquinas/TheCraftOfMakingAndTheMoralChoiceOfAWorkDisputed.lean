import Scholasticism.Aquinas.PropheticVocationAnUnusedCapacityAndTheDistinctionOfTwoKindsOfFearDisputed

namespace Aquinas.TheCraftOfMakingAndTheMoralChoiceOfAWorkDisputed

/-- II-II.134.1, arg. 1. The objection cites both the connection of virtues and a liberal person who performs no magnificent act. The earlier result on magnanimity shows precisely which generalization about actual exercise this example defeats. -/
theorem aristotles_liberal_person_who_performs_no_magnificent_work_is_a_counterexample_to_the_connection_of_acts
    {P : Type}
    (liberal performsMagnificentWork : P → Prop)
    (person : P)
    (virtue : liberal person)
    (lackingMeans : ¬ performsMagnificentWork person) :
    ¬ (∀ p, liberal p → performsMagnificentWork p) := Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed.the_connection_of_habits_does_not_yield_universal_actual_performance_of_great_works liberal performsMagnificentWork person virtue lackingMeans

/-- II-II.134.1, arg. 2. The objection places great and small at opposite ends of a scale of quantity. It treats the absolute comparison with ordinary work as if it measured excess relative to reason. -/
theorem exceeding_an_ordinary_scale_of_work_would_exceed_the_mean_only_under_an_absolute_measure
    (size usual due : Nat)
    (great : usual < size)
    (identification : due = usual) :
    due < size := identification ▸ great

/-- II-II.134.1, arg. 3. The objection contrasts Aristotle’s description with the natural inclination to provide for oneself. The incompatibility requires that due self-care always take the form of great personal spending. -/
theorem a_judgment_against_magnificence_from_self_care_needs_every_form_of_self_care_to_include_personal_lavishness
    {P : Type}
    (doesNotSpendLavishlyOnSelf providesForSelf : P → Prop)
    (person : P)
    (restraint : doesNotSpendLavishlyOnSelf person)
    (bridge : ∀ p, providesForSelf p → ¬ doesNotSpendLavishlyOnSelf p) :
    ¬ providesForSelf person := fun h => bridge person h restraint

/-- II-II.134.1, arg. 4. The fourth objection cites the technical definition of art in Ethics 6. The earlier result on craft makes an evaluation depend on the quality of the work. It therefore does not settle the separate question about the moral choice governing the use of skill. -/
theorem possession_of_craft_can_be_tested_by_the_work_without_deciding_the_moral_disposition_of_the_maker
    {P W S : Type}
    (workOf : P → W)
    (quality : W → S)
    (assessment : P → S)
    (p q : P)
    (criterion : ∀ x, assessment x = quality (workOf x))
    (sameProductQuality : quality (workOf p) = quality (workOf q)) :
    assessment p = assessment q := Aquinas.MoralIntellectualVirtues.craft_is_assessed_by_the_work workOf quality assessment p q criterion sameProductQuality

/-- II-II.134.1, s. c.. The contrary reads the Psalm’s ascription of magnificence to divine power through an explicit theological premise about human virtue as participation. The analogy is confined to the corresponding perfection. -/
theorem the_psalmists_divine_attribution_enters_the_argument_through_a_principle_of_human_participation
    {D H : Type}
    (ascribedToPower : D → Prop)
    (participates : H → D → Prop)
    (humanVirtue : H → Prop)
    (divineGreatness : D)
    (humanExcellence : H)
    (psalm : ascribedToPower divineGreatness)
    (likeness : participates humanExcellence divineGreatness)
    (analogy : ∀ h d, ascribedToPower d → participates h d → humanVirtue h) :
    humanVirtue humanExcellence := analogy humanExcellence divineGreatness psalm likeness

/-- II-II.134.1, ad 1. Aquinas distinguishes habit or proximate disposition from actual execution. Applying the earlier account of connection through prudence to perfect virtues gives the conclusion in the habitual case, while absence of present means remains possible. -/
theorem the_connection_of_liberality_and_magnificence_can_hold_even_when_external_means_for_its_exercise_are_lacking
    {P V : Type}
    (hasPerfect rightEnd : P → V → Prop)
    (prudent hasMeans : P → Prop)
    (person : P)
    (liberality magnificence : V)
    (possession : hasPerfect person liberality)
    (choice : ∀ x v, hasPerfect x v → prudent x)
    (principles : ∀ x, prudent x → ∀ v, rightEnd x v)
    (formation : ∀ x v, prudent x → rightEnd x v → hasPerfect x v)
    (lacking : ¬ hasMeans person) :
    hasPerfect person magnificence ∧ ¬ hasMeans person := Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed.the_connection_of_habits_through_prudence_is_compatible_with_the_absence_of_a_present_occasion_for_magnanimity hasPerfect rightEnd prudent hasMeans person liberality magnificence possession choice principles formation lacking

/-- II-II.134.1, ad 2. The reply expressly recalls magnanimity’s mean. Relabeling the measured magnitude as expenditure shows that it can exceed an ordinary threshold without any deviation from the due measure. -/
theorem a_large_expenditure_can_fulfil_the_rational_mean_when_it_equals_what_the_work_calls_for
    (amount due ordinary : Nat)
    (large : ordinary < amount)
    (measure : amount = due) :
    ordinary < amount ∧ (¬ amount < due ∧ ¬ due < amount) := Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed.a_great_claim_can_remain_at_the_rational_mean_if_it_equals_what_is_due amount due ordinary large measure

/-- II-II.134.1, ad 3. Public and sacred works are normally greater in the comparison. A lasting house or the uncommon occasion of a wedding can nevertheless warrant a great personal work. The exceptional case rules out an absolute exclusion. -/
theorem care_for_ones_own_household_can_be_a_fitting_case_of_magnificence_when_the_occasion_has_due_greatness
    {A : Type}
    (personal hasDueGreatness fitsMagnificence : A → Prop)
    (housing : A)
    (household : personal housing)
    (enduring : hasDueGreatness housing)
    (criterion : ∀ a, hasDueGreatness a → fitsMagnificence a) :
    ¬ (∀ a, personal a → ¬ fitsMagnificence a) := fun h => h housing household (criterion housing enduring)

/-- II-II.134.1, ad 4. Aquinas takes art as a principle in reason and moral virtue as the disposition of appetite toward its right use. The earlier account of craft and prudence applies to a maker who has the skill but lacks the due appetite. -/
theorem technical_skill_can_be_present_without_the_right_appetite_that_governs_its_magnificent_use
    {P : Type}
    (craft rightAppetite choosesRightUse : P → Prop)
    (artisan : P)
    (skill : craft artisan)
    (disordered : ¬ rightAppetite artisan)
    (choice : ∀ p, choosesRightUse p → rightAppetite p) :
    craft artisan ∧ ¬ choosesRightUse artisan := Aquinas.MoralIntellectualVirtues.art_and_prudence_require_different_dispositions craft rightAppetite choosesRightUse artisan skill disordered choice

/-- II-II.134.2, arg. 1. The objector invokes a great work of temperance. A case consisting in regulation of appetite without an external product instantiates the answer’s distinction between performing an action and making something. -/
theorem a_great_work_of_temperance_shows_that_greatness_of_action_is_wider_than_external_making
    {A : Type}
    (greatAction hasProduct technicalMaking : A → Prop)
    (temperateChoice : A)
    (great : greatAction temperateChoice)
    (immanent : ¬ hasProduct temperateChoice)
    (production : ∀ a, technicalMaking a → hasProduct a) :
    ∃ a, greatAction a ∧ ¬ technicalMaking a := Aquinas.MagnificenceAndExpense.making_in_the_technical_sense_has_a_narrower_extension_than_action_in_general greatAction hasProduct technicalMaking temperateChoice great immanent production

/-- II-II.134.2, arg. 2. The objection ascribes aiming at a great object to magnanimity. Its conclusion that magnificence is the same virtue presupposes that aiming at greatness identifies a single virtue independently of the kind of action. -/
theorem sharing_an_intention_toward_greatness_identifies_two_virtues_only_if_the_common_description_is_sufficient_for_identity
    {V : Type}
    (aimsAtGreat : V → Prop)
    (magnanimity magnificence : V)
    (broadAim : aimsAtGreat magnanimity)
    (plannedWork : aimsAtGreat magnificence)
    (identity : ∀ v w, aimsAtGreat v → aimsAtGreat w → v = w) :
    magnanimity = magnificence := identity magnanimity magnificence broadAim plannedWork

/-- II-II.134.2, arg. 3. Exodus 15 and the Psalm associate magnificence with holiness. The identification with religion would follow only if this association denoted identity and holiness were taken in the cited sense of religion. -/
theorem the_scriptural_association_of_magnificence_with_holiness_requires_more_than_an_order_of_one_to_the_other_to_establish_identity
    {V : Type}
    (joined : V → V → Prop)
    (magnificence holiness religion : V)
    (scripture : joined magnificence holiness)
    (assimilation : ∀ v w, joined v w → v = w)
    (denomination : holiness = religion) :
    magnificence = religion := (assimilation magnificence holiness scripture).trans denomination

/-- II-II.134.2, s. c.. The contrary cites Aristotle’s list of special virtues. The answer specifies the relevant excellence as a great produced work in quantity, value or dignity, giving an object to which the special classification can apply. -/
theorem aristotles_enumeration_as_a_special_virtue_applies_to_a_determinate_excellence_in_the_produced_work
    {V : Type}
    (rankedSeparately hasSpecialObject countedSpecial : V → Prop)
    (magnificence : V)
    (ethics : rankedSeparately magnificence)
    (determinateMatter : hasSpecialObject magnificence)
    (readingOfList : ∀ v, rankedSeparately v → hasSpecialObject v → countedSpecial v) :
    countedSpecial magnificence := readingOfList magnificence ethics determinateMatter

/-- II-II.134.2, ad 1. The reply reserves technical making for work in exterior matter. A great internal act of temperance or understanding supplies the counterexample to assigning a produced artifact to every perfect operation. -/
theorem an_excellent_immanent_act_can_be_great_in_its_kind_without_being_a_great_artifact
    {A : Type}
    (greatInKind externalProduct technicalMaking : A → Prop)
    (immanentAct : A)
    (excellence : greatInKind immanentAct)
    (inward : ¬ externalProduct immanentAct)
    (technical : ∀ a, technicalMaking a → externalProduct a) :
    ¬ (∀ a, greatInKind a → technicalMaking a) := fun h => inward (technical immanentAct (h immanentAct excellence))

/-- II-II.134.2, ad 2. The reply reads Cicero’s thought as interior intention and administration as outward execution. Magnanimity can extend to other actions. A great inward operation therefore separates a general intention toward great things from a plan for a great artifact. -/
theorem ciceros_planning_and_execution_of_a_great_work_fit_magnificence_under_the_more_specific_description
    {A : Type}
    (aimsAtGreat plansExternalWork executesWork : A → Prop)
    (contemplation project : A)
    (inward : aimsAtGreat contemplation ∧ ¬ plansExternalWork contemplation)
    (plan : plansExternalWork project)
    (administration : executesWork project) :
    ¬ (∀ a, aimsAtGreat a → plansExternalWork a) ∧ (∃ a, plansExternalWork a ∧ executesWork a) := ⟨fun h => inward.2 (h contemplation inward.1),⟨project,plan,administration⟩⟩

/-- II-II.134.2, ad 3. Aquinas treats divine honor as the highest end a human work can serve. The earlier account of religion distinguishes worship’s immediate orientation from the order of a work contributing to worship’s end. -/
theorem a_magnificent_work_ordered_to_divine_honor_can_serve_religion_through_its_end
    {V : Type}
    (immediatelyHonors indirectlyServes : V → Prop)
    (higherInOrder : V → V → Prop)
    (religion magnificence : V)
    (worship : immediatelyHonors religion)
    (service : indirectlyServes magnificence)
    (precedence : ∀ v w, immediatelyHonors v → indirectlyServes w → higherInOrder v w) :
    higherInOrder religion magnificence := Aquinas.ReligionAsVirtue.the_immediate_order_to_divine_honor_explains_religions_rank_among_moral_virtues immediatelyHonors indirectlyServes higherInOrder religion magnificence worship service precedence

end Aquinas.TheCraftOfMakingAndTheMoralChoiceOfAWorkDisputed
