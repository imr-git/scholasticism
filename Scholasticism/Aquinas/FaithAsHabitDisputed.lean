import Scholasticism.Aquinas.ConfessionDisputed
import Scholasticism.Aquinas.FaithAsVirtue

namespace Aquinas.FaithAsHabitDisputed

/-- II-II.4.1, arg. 1. The objection gives the word substance its highest-genus sense and uses the distinction between substance and quality. -/
theorem faith_as_a_quality_cannot_be_substance_in_the_categorial_sense
    {O : Type}
    (quality categorialSubstance : O → Prop)
    (faith : O)
    (virtue : quality faith)
    (exclusiveCategories : ∀ x, quality x → ¬ categorialSubstance x) :
    ¬ categorialSubstance faith := exclusiveCategories faith virtue

/-- II-II.4.1, arg. 2. The objection takes a hoped-for thing as the proper object of hope and supposes that distinct virtues must have exclusive proper objects. -/
theorem treating_every_object_named_in_a_definition_as_proper_would_assign_hope_and_faith_one_object
    {O : Type}
    (properToHope properToFaith : O → Prop)
    (futureGood : O)
    (hopeObject : properToHope futureGood)
    (exclusive : ∀ x, properToHope x → ¬ properToFaith x) :
    ¬ properToFaith futureGood := exclusive futureGood hopeObject

/-- II-II.4.1, arg. 3. The objection grants that charity more fully perfects faith than hope and would rank objects in the definition by that comparison. -/
theorem a_rule_selecting_the_more_perfecting_virtue_would_favor_charity_in_the_definition
    {V : Type}
    (perfectsMore preferableObject : V → V → Prop)
    (charity hope : V)
    (superiority : perfectsMore charity hope)
    (proposedRule : ∀ v w, perfectsMore v w → preferableObject v w) :
    preferableObject charity hope := proposedRule charity hope superiority

/-- II-II.4.1, arg. 4. The objection reads substance and argument as separate, unsubordinated genera. -/
theorem exclusive_coordinate_genera_cannot_both_classify_the_same_thing
    {O : Type}
    (substanceGenus argumentGenus : O → Prop)
    (separateGenera : ∀ x, substanceGenus x → ¬ argumentGenus x) :
    ¬ (∃ x, substanceGenus x ∧ argumentGenus x) := by
  rintro ⟨x, first, second⟩
  exact separateGenera x first second

/-- II-II.4.1, arg. 5. The objection treats every ground of assent on the model of a demonstration which makes the conclusion manifest. -/
theorem if_every_argument_makes_its_object_manifest_there_cannot_be_an_argument_for_the_unseen
    {C : Type}
    (hasArgument manifest : C → Prop)
    (evidentialRule : ∀ c, hasArgument c → manifest c) :
    ¬ (∃ c, hasArgument c ∧ ¬ manifest c) := by
  rintro ⟨c, ground, hidden⟩
  exact hidden (evidentialRule c ground)

/-- II-II.4.1, s. c.. Aquinas appeals to the apostolic authority of Hebrews 11 to support reception of the description. -/
theorem apostolic_authority_supplies_the_ground_for_receiving_the_description_in_hebrews
    {D : Type}
    (apostolicDescription authoritative acceptable : D → Prop)
    (formula : D)
    (attribution : apostolicDescription formula)
    (reception : ∀ d, apostolicDescription d → authoritative d)
    (authorityRule : ∀ d, authoritative d → acceptable d) :
    acceptable formula := authorityRule formula (reception formula attribution)

/-- II-II.4.1, ad 1. Aquinas understands substance analogically as a beginning containing in potency what will follow. -/
theorem substance_in_the_sense_of_an_inchoate_principle_need_not_be_categorial_substance
    {O : Type}
    (initialPrinciple containsVirtually calledSubstance categoricallySubstance : O → Prop)
    (beginning : O)
    (incipience : initialPrinciple beginning)
    (virtualInclusion : containsVirtually beginning)
    (usage : ∀ x, initialPrinciple x → containsVirtually x → calledSubstance x)
    (category : ¬ categoricallySubstance beginning) :
    ∃ x, calledSubstance x ∧ ¬ categoricallySubstance x := ⟨beginning, usage beginning incipience virtualInclusion, category⟩

/-- II-II.4.1, ad 2. Aquinas makes the end shared with hope relevant because the will commands the intellect’s assent. -/
theorem an_end_of_the_commanding_will_can_enter_the_definition_of_an_intellectual_act
    {A E : Type}
    (commandedByWill : A → Prop)
    (willedEnd : E → Prop)
    (orderedTo : A → E → Prop)
    (act : A)
    (hopedFor : E)
    (command : commandedByWill act)
    (hope : willedEnd hopedFor)
    (endRule : ∀ a e, commandedByWill a → willedEnd e → orderedTo a e) :
    orderedTo act hopedFor := endRule act hopedFor command hope

/-- II-II.4.1, ad 3. Hope concerns an absent good, while love can extend to what is present and seen; the latter is the counterexample to using love alone to pick out absence. -/
theorem being_loved_does_not_alone_distinguish_an_absent_object
    {O : Type}
    (loved present absent : O → Prop)
    (seenGood : O)
    (love : loved seenGood)
    (perception : present seenGood)
    (opposition : ∀ x, present x → ¬ absent x) :
    ¬ (∀ x, loved x → absent x) := fun h => opposition seenGood perception (h seenGood love)

/-- II-II.4.1, ad 4. The two expressions in Hebrews describe the same act in relation to different objects. -/
theorem two_aspects_of_one_act_need_not_be_two_coordinate_genera
    {A O : Type}
    (anticipates suppliesGroundFor : A → O → Prop)
    (act : A)
    (hopedFor unseen : O)
    (inchoation : anticipates act hopedFor)
    (assent : suppliesGroundFor act unseen) :
    ∃ a, anticipates a hopedFor ∧ suppliesGroundFor a unseen := ⟨act, inchoation, assent⟩

/-- II-II.4.1, ad 5. Aquinas distinguishes demonstration from a thing’s proper principles from assent on the authority of divine testimony. -/
theorem a_ground_from_divine_authority_can_support_assent_while_leaving_the_object_unseen
    {C : Type}
    (divinelyAttested hasGround intrinsicallyManifest : C → Prop)
    (article : C)
    (authority : divinelyAttested article)
    (warrant : ∀ c, divinelyAttested c → hasGround c)
    (unseen : ¬ intrinsicallyManifest article) :
    ¬ (∀ c, hasGround c → intrinsicallyManifest c) := fun h => unseen (h article (warrant article authority))

/-- II-II.4.2, arg. 1. The objection interprets Augustine’s statement as a placement of the habit itself in a faculty distinct from intellect. -/
theorem if_augustines_placement_in_the_will_designated_the_sole_subject_it_would_exclude_intellect
    {P : Type}
    (subjectOfFaith : P → Prop)
    (will intellect : P)
    (augustinianReading : subjectOfFaith will)
    (distinct : will ≠ intellect)
    (singleSubject : ∀ p q, subjectOfFaith p → subjectOfFaith q → p = q) :
    ¬ subjectOfFaith intellect := fun h => distinct (singleSubject will intellect augustinianReading h)

/-- II-II.4.2, arg. 2. The objection derives praise for believing from obedience and locates obedience in the will. -/
theorem making_the_power_responsible_for_praise_the_sole_subject_would_assign_faith_to_will
    {P : Type}
    (powerOfObedience groundsPraise subjectOfFaith : P → Prop)
    (will : P)
    (obedience : powerOfObedience will)
    (praiseworthy : ∀ p, powerOfObedience p → groundsPraise p)
    (proposedPlacement : ∀ p, groundsPraise p → subjectOfFaith p) :
    subjectOfFaith will := proposedPlacement will (praiseworthy will obedience)

/-- II-II.4.2, arg. 3. The objection uses faith’s relation to action and its eternal object to reject in turn the two proposed intellectual subjects. -/
theorem excluding_both_speculative_and_practical_intellect_would_exclude_intellect_altogether
    {A : Type}
    (intellectual speculative practical : A → Prop)
    (faith : A)
    (division : ∀ x, intellectual x → speculative x ∨ practical x)
    (effectiveInAction : ¬ speculative faith)
    (eternalObject : ¬ practical faith) :
    ¬ intellectual faith := fun h => (division faith h).elim effectiveInAction eternalObject

/-- II-II.4.2, s. c.. Aquinas reads First Corinthians 13 as describing faith’s succession by vision and applies a further premise concerning the subject of these cognitions. -/
theorem succession_by_intellectual_vision_supports_an_intellectual_subject_for_faith
    {A P : Type}
    (succeeds : A → A → Prop)
    (subjectOf : A → P)
    (faith vision : A)
    (intellect : P)
    (paulineSuccession : succeeds vision faith)
    (visionSubject : subjectOf vision = intellect)
    (continuity : ∀ a b, succeeds a b → subjectOf a = subjectOf b) :
    subjectOf faith = intellect := (continuity vision faith paulineSuccession).symm.trans visionSubject

/-- II-II.4.2, ad 1. Aquinas takes Augustine to refer to the act of faith as commanded by the will and elicited in the intellect. -/
theorem the_wills_command_of_assent_preserves_the_act_of_the_intellect
    {A P : Type}
    (commanded elicited : A → P → Prop)
    (act : A)
    (will intellect : P)
    (motion : commanded act will)
    (assent : elicited act intellect)
    (distinction : will ≠ intellect) :
    ∃ a, ∃ p q, p ≠ q ∧ commanded a p ∧ elicited a q := ⟨act, will, intellect, distinction, motion, assent⟩

/-- II-II.4.2, ad 2. The will’s readiness to command leaves a further question about the intellect’s disposition to carry out the command. -/
theorem well_disposed_obedience_requires_the_commanding_and_the_assenting_power
    {A : Type}
    (willing intellectuallyDisposed fullyDisposed : A → Prop)
    (act : A)
    (readiness : willing act)
    (impediment : ¬ intellectuallyDisposed act)
    (furtherCondition : ∀ a, fullyDisposed a → intellectuallyDisposed a) :
    ¬ (∀ a, willing a → fullyDisposed a) := fun h => impediment (furtherCondition act (h act readiness))

/-- II-II.4.2, ad 3. Aquinas appeals to first truth as an end of desire to explain how a speculative act bears on practice. -/
theorem a_speculative_grasp_of_first_truth_can_direct_action_as_an_end
    {T : Type}
    (speculativelyKnown endOfAction canGuide : T → Prop)
    (truth : T)
    (objectOfFaith : speculativelyKnown truth)
    (endOfDesire : endOfAction truth)
    (guidance : ∀ t, speculativelyKnown t → endOfAction t → canGuide t) :
    ∃ t, speculativelyKnown t ∧ canGuide t := ⟨truth, objectOfFaith, guidance truth objectOfFaith endOfDesire⟩

/-- II-II.4.3, arg. 1. The objection places faith and charity in distinct species of virtue and construes form as that which specifies a thing intrinsically. -/
theorem a_rule_accounting_only_for_intrinsic_specific_form_would_exclude_charity_as_form_of_faith
    {V : Type}
    (distinctSpecies intrinsicallyForms : V → V → Prop)
    (faith charity : V)
    (paulineDivision : distinctSpecies charity faith)
    (intrinsicRule : ∀ v w, distinctSpecies v w → ¬ intrinsicallyForms v w) :
    ¬ intrinsicallyForms charity faith := intrinsicRule charity faith paulineDivision

/-- II-II.4.3, arg. 2. The objection applies the rule that an intrinsic form and what it forms are in one subject. -/
theorem requiring_a_common_subject_would_block_an_intrinsic_form_in_two_powers
    {V P : Type}
    (subjectOf : V → P)
    (intrinsicForm : V → V → Prop)
    (charity faith : V)
    (differentPowers : subjectOf charity ≠ subjectOf faith)
    (commonSubject : ∀ v w, intrinsicForm v w → subjectOf v = subjectOf w) :
    ¬ intrinsicForm charity faith := fun h => differentPowers (commonSubject charity faith h)

/-- II-II.4.3, arg. 3. The objection treats obedience from Romans 1 as the volitional origin of believing and takes this priority to identify form. -/
theorem obediences_role_as_a_volitional_principle_does_not_by_itself_settle_which_principle_forms_the_act
    {V : Type}
    (volitionalPrinciple formsFaith : V → Prop)
    (obedience : V)
    (romans : volitionalPrinciple obedience)
    (inferenceToForm : ∀ v, volitionalPrinciple v → formsFaith v) :
    formsFaith obedience := inferenceToForm obedience romans

/-- II-II.4.3, s. c.. Aquinas joins the claim that faith works through love to a form-principle about the action of a thing. -/
theorem working_through_love_supplies_the_counterargument_for_charity_as_form
    {V : Type}
    (worksThrough formOf : V → V → Prop)
    (faith love : V)
    (paulineClaim : worksThrough faith love)
    (operationRule : ∀ v w, worksThrough v w → formOf w v) :
    formOf love faith := operationRule faith love paulineClaim

/-- II-II.4.3, ad 1. The reply distinguishes distinct habits from their joint determination of one act. -/
theorem one_act_can_receive_ordered_determinations_from_more_than_one_habit
    {H A : Type}
    (informs : H → A → Prop)
    (faith charity : H)
    (act : A)
    (intellectual : informs faith act)
    (finalEnd : informs charity act)
    (distinctHabits : faith ≠ charity) :
    ∃ a, ∃ h k, h ≠ k ∧ informs h a ∧ informs k a := ⟨act, faith, charity, distinctHabits, intellectual, finalEnd⟩

/-- II-II.4.3, ad 2. Aquinas grants the argument about the intrinsic form of a habit and changes the formal relation under discussion to the ordering of its act. -/
theorem informing_an_act_is_a_different_relation_from_inhering_in_the_same_power
    {H A P : Type}
    (subjectOf : H → P)
    (elicits ordersAct : H → A → Prop)
    (faith charity : H)
    (belief : A)
    (separateSubjects : subjectOf charity ≠ subjectOf faith)
    (intellectualAct : elicits faith belief)
    (moralOrder : ordersAct charity belief) :
    (∃ a, elicits faith a ∧ ordersAct charity a) ∧ subjectOf charity ≠ subjectOf faith := ⟨⟨belief, intellectualAct, moralOrder⟩, separateSubjects⟩

/-- II-II.4.3, ad 3. Aquinas treats charity as forming obedience itself, so that recognition of obedience’s role need not displace charity. -/
theorem a_principle_that_orders_obedience_can_reach_the_act_that_obedience_commands
    {V A : Type}
    (informedBy : V → V → Prop)
    (commands orders : V → A → Prop)
    (obedience charity : V)
    (act : A)
    (formsObedience : informedBy obedience charity)
    (command : commands obedience act)
    (transmission : ∀ v w a, informedBy v w → commands v a → orders w a) :
    orders charity act := transmission obedience charity act formsObedience command

/-- II-II.4.4, arg. 1. The objection applies the end of what is partial in First Corinthians 13 to the unformed habit as such. -/
theorem treating_every_imperfection_as_essential_would_exclude_numerical_persistence
    {H : Type}
    (imperfect becomesPerfect persistsThroughChange : H → Prop)
    (faith : H)
    (initialCondition : imperfect faith)
    (afterward : becomesPerfect faith)
    (displacement : ∀ h, imperfect h → becomesPerfect h → ¬ persistsThroughChange h) :
    ¬ persistsThroughChange faith := displacement faith initialCondition afterward

/-- II-II.4.4, arg. 2. The objection construes the description of dead faith in James through the literal premise that the dead cannot become living. -/
theorem taking_dead_faith_as_dead_in_the_same_sense_as_a_dead_animal_would_preclude_revival
    {H : Type}
    (dead canRevive : H → Prop)
    (faith : H)
    (james : dead faith)
    (proposedUniformSense : ∀ h, dead h → ¬ canRevive h) :
    ¬ canRevive faith := proposedUniformSense faith james

/-- II-II.4.4, arg. 3. The objection takes the creation of faith in an unbeliever as the required mode of the equal divine gift to a believer. -/
theorem identifying_equal_effect_with_identical_production_would_require_a_second_habit_in_the_believer
    {P : Type}
    (receivesGrace newHabit : P → Prop)
    (believer nonbeliever : P)
    (recipients : receivesGrace believer ∧ receivesGrace nonbeliever)
    (newlyCreated : newHabit nonbeliever)
    (proposedSameness : ∀ p q, receivesGrace p → receivesGrace q → newHabit p → newHabit q) :
    newHabit believer := proposedSameness nonbeliever believer recipients.2 recipients.1 newlyCreated

/-- II-II.4.4, arg. 4. The objection construes the differing states of faith as alteration in an accident and applies the premise that accidents do not undergo alteration. -/
theorem assigning_the_change_to_the_accident_itself_would_conflict_with_the_boethian_premise
    {H : Type}
    (accident alteredInItself : H → Prop)
    (faith : H)
    (category : accident faith)
    (boethian : ∀ h, accident h → ¬ alteredInItself h) :
    ¬ alteredInItself faith := boethian faith category

/-- II-II.4.4, s. c.. The gloss on James permits the faith previously described as dead to revive. The reading tracks one bearer through the change. -/
theorem the_language_of_revival_in_the_gloss_presupposes_the_continuity_of_what_revives
    {H : Type}
    (formerlyDead revives nowLiving : H → Prop)
    (faith : H)
    (earlier : formerlyDead faith)
    (gloss : revives faith)
    (senseOfRevival : ∀ h, revives h → nowLiving h) :
    ∃ h, formerlyDead h ∧ nowLiving h := ⟨faith, earlier, senseOfRevival faith gloss⟩

/-- II-II.4.4, ad 1. Aquinas distinguishes an incidental limitation such as youth from essential obscurity in the contrast between faith and vision. -/
theorem growing_beyond_childhood_gives_a_counterexample_to_universal_displacement_by_perfection
    {P T : Type}
    (child adult : P → T → Prop)
    (person : P)
    (earlier later : T)
    (youth : child person earlier)
    (maturity : adult person later)
    (opposition : ∀ p t, adult p t → ¬ child p t) :
    ∃ p, child p earlier ∧ ¬ child p later := ⟨person, youth, opposition person later maturity⟩

/-- II-II.4.4, ad 2. Aquinas distinguishes the animal soul as essential form from charity as the form of a believing act. -/
theorem the_life_of_faith_and_an_animals_substantial_life_differ_as_to_essentiality
    {F : Type}
    (calledLife essentialToBearer : F → Prop)
    (animalSoul charity : F)
    (twoUses : calledLife animalSoul ∧ calledLife charity)
    (essentialSoul : essentialToBearer animalSoul)
    (actForm : ¬ essentialToBearer charity) :
    (∃ f, calledLife f ∧ essentialToBearer f) ∧ ¬ (∀ f, calledLife f → essentialToBearer f) := ⟨⟨animalSoul, twoUses.1, essentialSoul⟩, fun h => actForm (h charity twoUses.2)⟩

/-- II-II.4.4, ad 3. Aquinas compares grace to light sustaining illumination, distinguishing confirmation of the believer’s habit from first production in another. -/
theorem sustaining_an_existing_habit_and_creating_a_new_one_can_both_be_effects_of_grace
    {P : Type}
    (graceWorks createsHabit confirmsHabit : P → Prop)
    (believer convert : P)
    (sustaining : graceWorks believer ∧ confirmsHabit believer)
    (producing : graceWorks convert ∧ createsHabit convert)
    (alreadyPresent : ¬ createsHabit believer) :
    (∃ p, graceWorks p ∧ createsHabit p) ∧ ∃ p, graceWorks p ∧ confirmsHabit p ∧ ¬ createsHabit p := ⟨⟨convert, producing⟩, believer, sustaining.1, sustaining.2, alreadyPresent⟩

/-- II-II.4.4, ad 4. The reply distinguishes sameness of the habit of faith from the changing condition of its subject. -/
theorem change_in_the_bearers_charity_need_not_change_which_habit_the_bearer_has
    {H T : Type}
    (possessedHabit : T → H)
    (hasCharity : T → Prop)
    (before after : T)
    (sameHabit : possessedHabit before = possessedHabit after)
    (firstState : ¬ hasCharity before)
    (secondState : hasCharity after) :
    possessedHabit before = possessedHabit after ∧ ¬ (hasCharity before ↔ hasCharity after) := ⟨sameHabit, fun h => firstState (h.2 secondState)⟩

end Aquinas.FaithAsHabitDisputed
