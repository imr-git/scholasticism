import Scholasticism.Lombard.ElectionAndImmutableKnowledgeArguments
namespace Lombard

/-- I.42.2 §§1–3. God causes a creature to walk without executing walking by bodily organs. -/
theorem bringing_about_a_bodily_action_does_not_require_having_its_organs {Agent : Type}
    (god : Agent)
    (causesWalking walks hasOrgans : Agent → Prop)
    (worksThrough : causesWalking god)
    (embodiment : ∀ p, walks p → hasOrgans p)
    (incorporeal : ¬ hasOrgans god) :
    causesWalking god ∧ ¬ walks god := by
  exact ⟨worksThrough, fun walking => incorporeal (embodiment god walking)⟩

/-- I.42.3 §4. Peter distinguishes being able to exercise the abilities one desires from causing every desired outcome. -/
theorem a_saints_wishes_for_his_own_power_do_not_make_him_omnipotent {Work : Type}
    (salvation : Work)
    (wantsAbility desiresOutcome canBringAbout : Work → Prop)
    (content : ∀ x, wantsAbility x → canBringAbout x)
    (intercession : desiresOutcome salvation)
    (limit : ¬ canBringAbout salvation) :
    (∀ x, wantsAbility x → canBringAbout x) ∧ ¬ (∀ x, desiresOutcome x → canBringAbout x) := by
  exact ⟨content, fun allOutcomes => limit (allOutcomes salvation intercession)⟩

/-- I.43 §§1–5. Conditional fittingness and actual debt cannot be freely substituted in restricting divine power. -/
theorem conditional_justice_of_an_alternative_does_not_make_it_obligatory {Work : Type}
    (alternative : Work)
    (wouldBeJust owed performed : Work → Prop)
    (fitting : wouldBeJust alternative)
    (omitted : ¬ performed alternative)
    (discharges : ∀ x, owed x → performed x) :
    wouldBeJust alternative ∧ ¬ owed alternative := by
  exact ⟨fitting, fun debt => omitted (discharges alternative debt)⟩

/-- I.43 §6 expressly refers back to the treatment of foreknowledge. A never-actual work may be performed with foresight in another possible course. -/
theorem an_alternative_work_can_be_foreknown_there_without_being_foreknown_as_actual {Order : Type}
    (actual other : Order)
    (foreknown performed : Order → Prop)
    (absent : ¬ performed actual)
    (possibleWork : performed other)
    (factivity : ∀ w, foreknown w → performed w)
    (prevision : ∀ w, performed w → foreknown w) :
    (∃ w, performed w ∧ foreknown w) ∧ ¬ foreknown actual := by
  have prior := foreknowledge_is_infallible_in_each_circumstance other foreknown performed factivity (prevision other possibleWork) ⟨actual, absent⟩
  exact ⟨⟨other, prior.1, prevision other possibleWork⟩, fun h => absent (factivity actual h)⟩

/-- I.44.1 §§2–4. A capacity can be increased by its maker; a present limitation cannot prove every possible effect no better. -/
theorem enlarging_created_capacity_can_improve_the_created_effect {Condition Good : Type}
    (actual enlarged : Condition)
    (good : Good)
    (canReceive : Condition → Good → Prop)
    (possible : Condition → Prop)
    (limitation : ¬ canReceive actual good)
    (greater : canReceive enlarged good)
    (maker : possible enlarged) :
    (∃ c, possible c ∧ canReceive c good) ∧ actual ≠ enlarged := by
  exact ⟨⟨enlarged, maker, greater⟩, fun same => limitation (same ▸ greater)⟩

/-- I.44.2 §§2–4 explicitly parallels I.41.3 on changing expressions for one event. Transfer equality of the referent to the object of power. -/
theorem the_same_resurrection_under_different_tenses_has_one_object_of_power {Expression Event Power : Type}
    (futureWords pastWords : Expression)
    (resurrection : Event)
    (designates : Expression → Event)
    (power : Event → Power)
    (first : designates futureWords = resurrection)
    (later : designates pastWords = resurrection)
    (words : futureWords ≠ pastWords) :
    futureWords ≠ pastWords ∧ power (designates futureWords) = power (designates pastWords) := by
  have terms := earlier_and_later_tense_descriptions_can_designate_the_same_known_event futureWords pastWords resurrection designates first later words
  exact ⟨terms.1, congrArg power terms.2⟩

/-- I.42. Lombard distinguishes the Son’s per se exercise of natural power from the a se possession of unreceived power. SCTA pll1d42c3-d1e3648. -/
theorem acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself {Person : Type}
    (son : Person)
    (actsByOwnPower receivedPower powerFromSelf : Person → Prop)
    (exercise : actsByOwnPower son)
    (origin : receivedPower son)
    (distinction : ∀ p, powerFromSelf p → ¬ receivedPower p) :
    ¬ (∀ p, actsByOwnPower p → powerFromSelf p) := by
  intro transfer
  exact distinction son (transfer son exercise) origin

/-- I.44. Augustine’s comparison of the economy of redemption with other possible means distinguishes incomparable fittingness from necessity of this means. SCTA pll1d44c1-d1e3570. -/
theorem the_most_fitting_means_of_healing_need_not_be_the_only_possible_means {Means : Type}
    (incarnation alternative : Means)
    (possible moreFittingThanChosen : Means → Prop)
    (other : alternative ≠ incarnation)
    (available : possible alternative)
    (optimal : ∀ m, possible m → ¬ moreFittingThanChosen m) :
    (∃ m, possible m ∧ m ≠ incarnation) ∧ ¬ (∃ m, possible m ∧ moreFittingThanChosen m) := by
  refine ⟨⟨alternative, available, other⟩, ?_⟩
  rintro ⟨m, feasible, better⟩
  exact optimal m feasible better

/-- I.42 c.1. Augustine distinguishes the reason for the chosen sequence from a limit of power. SCTA pll1d42c1-d1e3528. -/
theorem creating_in_stages_does_not_exclude_the_power_to_create_simultaneously {Order : Type}
    (simultaneous successive : Order)
    (canCreate chosen : Order → Prop)
    (ability : canCreate simultaneous)
    (history : chosen successive)
    (different : simultaneous ≠ successive)
    (oneHistory : ∀ x y, chosen x → chosen y → x = y) :
    ¬ chosen simultaneous ∧ ¬ (∀ x, canCreate x → chosen x) := by
  have declined : ¬ chosen simultaneous := fun h => different (oneHistory simultaneous successive h history)
  exact ⟨declined, fun all => declined (all simultaneous ability)⟩

/-- I.42 c.3 §2. The testimony moves from what God wills and performs to the corresponding power. SCTA pll1d42c3-d1e3554. -/
theorem unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work {Work : Type}
    (willed performed possible : Work → Prop)
    (efficacy : ∀ w, willed w → performed w)
    (actuality : ∀ w, performed w → possible w) :
    (∀ w, willed w → possible w) ∧ ¬ (∃ w, willed w ∧ ¬ possible w) := by
  have power := fun w will => actuality w (efficacy w will)
  exact ⟨power, fun ⟨w, will, cannot⟩ => cannot (power w will)⟩

/-- I.43 c.1 §§1,3. The opponents infer that every possible work is actual through a requirement of justice or duty. SCTA pll1d43c1-d1e3504, pll1d43c1-d1e3518, pll1d43c1-d1e3563, pll1d43c1-d1e3568. -/
theorem the_necessitarians_restriction_follows_only_if_ability_and_obligation_are_linked_in_their_direction {Work : Type}
    (possible owed performed : Work → Prop)
    (restriction : ∀ w, possible w → owed w)
    (discharge : ∀ w, owed w → performed w) :
    (∀ w, possible w → performed w) ∧ (∀ w, ¬ performed w → ¬ possible w) := by
  have necessary := fun w able => discharge w (restriction w able)
  exact ⟨necessary, fun w absent able => absent (necessary w able)⟩

/-- I.43 c.1 §2. Augustine distinguishes what the just will does not choose from a lack of ability. SCTA pll1d43c1-d1e3528, pll1d43c1-d1e3558. -/
theorem the_address_to_lot_exhibits_a_qualified_cannot_compatible_with_ability_in_power {Work : Type}
    (actionBeforeArrival : Work)
    (withinPower justlyWilled permittedUnderResolution : Work → Prop)
    (power : withinPower actionBeforeArrival)
    (withheld : ¬ justlyWilled actionBeforeArrival)
    (restriction : ∀ w, permittedUnderResolution w → justlyWilled w) :
    ¬ permittedUnderResolution actionBeforeArrival ∧ ¬ (∀ w, ¬ permittedUnderResolution w → ¬ withinPower w) := by
  have excluded : ¬ permittedUnderResolution actionBeforeArrival := fun h => withheld (restriction actionBeforeArrival h)
  exact ⟨excluded, fun collapse => collapse actionBeforeArrival excluded power⟩

/-- I.43 c.1 §§4–5. Lombard denies that an immutable and right reason fixes every particular work uniquely. SCTA pll1d43c1-d1e3575, pll1d43c1-d1e3580, pll1d43c1-d1e3583. -/
theorem one_enduring_rational_ground_can_admit_two_different_dispositions_of_the_same_work {Order Ground Work : Type}
    (actual alternative : Order)
    (work : Work)
    (ground : Order → Ground)
    (performed : Order → Work → Prop)
    (sameReason : ground actual = ground alternative)
    (present : performed actual work)
    (otherwise : ¬ performed alternative work) :
    actual ≠ alternative ∧ ¬ (∀ a b, ground a = ground b → ∀ w, performed a w ↔ performed b w) := by
  have distinct : actual ≠ alternative := fun h => otherwise (h ▸ present)
  exact ⟨distinct, fun determination => otherwise ((determination actual alternative sameReason work).1 present)⟩

/-- I.43 c.1 §7. Lombard supplies the infinitival complement se posse in Augustine’s formula. SCTA pll1d43c1-d1e3607, pll1d43c1-d1e3627. -/
theorem willing_the_power_for_a_work_and_willing_the_work_differ_on_the_qualified_reading_of_augustine {Work : Type}
    (unperformed : Work)
    (canDo willsToBeAble willsToDo : Work → Prop)
    (ability : canDo unperformed)
    (scope : ∀ w, canDo w → willsToBeAble w)
    (notChosen : ¬ willsToDo unperformed) :
    willsToBeAble unperformed ∧ ¬ (∀ w, willsToBeAble w → willsToDo w) := by
  have endorsed := scope unperformed ability
  exact ⟨endorsed, fun collapse => notChosen (collapse unperformed endorsed)⟩

/-- I.43 c.1 §§8–9. One divine reality can be described through predicates with differently extensive objects. SCTA pll1d43c1-d1e3630, pll1d43c1-d1e3645, pll1d43c1-d1e3649, pll1d43c1-d1e3688, pll1d43c1-d1e3732. -/
theorem the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative {Work : Type}
    (alternative : Work)
    (willed performed possible : Work → Prop)
    (efficacy : ∀ w, willed w → performed w)
    (actuality : ∀ w, performed w → possible w)
    (inPower : possible alternative)
    (notWilled : ¬ willed alternative) :
    (∀ w, willed w → possible w) ∧ ¬ (∀ w, possible w → willed w) := by
  obtain ⟨included, _⟩ := unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work willed performed possible efficacy actuality
  exact ⟨included, fun converse => notWilled (converse alternative inPower)⟩

/-- I.43 c.1 §9. The Son’s possible request and the Father’s possible provision are distinct witnesses. SCTA pll1d43c1-d1e3655, pll1d43c1-d1e3670. -/
theorem matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response {Person Work : Type}
    (son father : Person)
    (request provision : Work)
    (canDo did : Person → Work → Prop)
    (petition : canDo son request)
    (noRequest : ¬ did son request)
    (response : canDo father provision)
    (noProvision : ¬ did father provision) :
    (∃ w, canDo son w ∧ ¬ did son w) ∧ (∃ w, canDo father w ∧ ¬ did father w) := by
  exact ⟨⟨request, petition, noRequest⟩, ⟨provision, response, noProvision⟩⟩

/-- I.43 c.1 §10. An alternative willing is distinguished from a temporal change of divine will. SCTA pll1d43c1-d1e3735. -/
theorem a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order {Order Time : Type}
    (actual alternative : Order)
    (chosen : Order → Time → Prop)
    (omitted : ∀ t, ¬ chosen actual t)
    (eternallyWilled : ∀ t, chosen alternative t) :
    (∀ t, chosen alternative t ∧ ¬ chosen actual t) ∧ ¬ (∃ before after, ¬ chosen alternative before ∧ chosen alternative after) := by
  exact ⟨fun t => ⟨eternallyWilled t, omitted t⟩, fun ⟨before, _, absent, _⟩ => absent (eternallyWilled before)⟩

/-- I.42. The example of building a house distinguishes the source of power from the proximate executor. SCTA pll1d42c3-d1e3642. -/
theorem the_divine_power_can_be_intrinsic_with_respect_to_a_work_effected_through_a_creature {Agent Work : Type}
    (god maker : Agent)
    (house : Work)
    (executes hasPowerOfSelf : Agent → Work → Prop)
    (worksThrough : Agent → Agent → Work → Prop)
    (construction : executes maker house)
    (mediation : worksThrough god maker house)
    (source : hasPowerOfSelf god house)
    (received : ¬ hasPowerOfSelf maker house) :
    (executes maker house ∧ ¬ hasPowerOfSelf maker house) ∧ (worksThrough god maker house ∧ hasPowerOfSelf god house) ∧ god ≠ maker := by
  exact ⟨⟨construction, received⟩, ⟨mediation, source⟩, fun equal => received (equal ▸ source)⟩

/-- I.44. Lombard considers an exhaustive disjunction proposed for why a created thing could not be improved. SCTA pll1d44c1-d1e3535. -/
theorem neither_absolute_perfection_nor_a_merely_present_capacity_establishes_an_unsurpassable_created_good {Condition Good : Type}
    (actual enlarged : Condition)
    (furtherGood : Good)
    (receives : Condition → Good → Prop)
    (possible : Condition → Prop)
    (unsurpassable complete : Prop)
    (alternatives : unsurpassable → complete ∨ (∀ c, possible c → ¬ receives c furtherGood))
    (creatorAlone : ¬ complete)
    (present : ¬ receives actual furtherGood)
    (enlargement : receives enlarged furtherGood)
    (power : possible enlarged) :
    ¬ unsurpassable ∧ actual ≠ enlarged := by
  have extension := enlarging_created_capacity_can_improve_the_created_effect actual enlarged furtherGood receives possible present enlargement power
  constructor
  · intro limit
    obtain full | capacity := alternatives limit
    · exact creatorAlone full
    · obtain ⟨c, achievable, better⟩ := extension.1
      exact capacity c achievable better
  · exact extension.2

/-- I.42. Lombard explains why possible sin denotes a weakness. Anyone who could commit a fault would be able to fail in acting in some circumstance. Such a possibility is incompatible with complete active power. SCTA pll1d42c2-d1e3513. -/
theorem a_capacity_for_a_fault_entails_the_ability_to_fail_in_acting_and_so_is_incompatible_with_omnipotence {Agent Course : Type}
    (god : Agent)
    (omnipotent : Agent → Prop)
    (available sins fails : Agent → Course → Prop)
    (divine : omnipotent god)
    (fault : ∀ a h, sins a h → fails a h)
    (perfection : ∀ a h, omnipotent a → available a h → ¬ fails a h) :
    (∀ a, (∃ h, available a h ∧ sins a h) → ¬ omnipotent a) ∧ ¬ (∃ h, available god h ∧ sins god h) := by
  have excludes : ∀ a, (∃ h, available a h ∧ sins a h) → ¬ omnipotent a := by
    intro agent possible complete
    obtain ⟨course, openCourse, sin⟩ := possible
    exact perfection agent course complete openCourse (fault agent course sin)
  exact ⟨excludes, fun possible => excludes god possible divine⟩

/-- I.42. Augustine distinguishes deception from a human speakers deliberate lie. The unerring divine Word excludes such a false expression even though its possibility can be witnessed in a human speaker. SCTA pll1d42c2-d1e3516. -/
theorem the_divine_words_truth_excludes_intentional_falsehood_even_when_a_human_speaker_can_utter_it {Content : Type}
    (claim : Content)
    (wordAffirms humanAffirms humanKnowsFalse trueContent : Content → Prop)
    (falseClaim : ¬ trueContent claim)
    (humanSpeech : humanAffirms claim)
    (deliberate : humanKnowsFalse claim)
    (verity : ∀ x, wordAffirms x → trueContent x) :
    (¬ wordAffirms claim ∧ humanAffirms claim ∧ humanKnowsFalse claim) ∧ ¬ (∀ x, humanAffirms x → wordAffirms x) ∧ (∀ x, wordAffirms x → ¬ (¬ trueContent x)) := by
  have excluded : ¬ wordAffirms claim := fun speaks => falseClaim (verity claim speaks)
  exact ⟨⟨excluded, humanSpeech, deliberate⟩, (fun transfer => excluded (transfer claim humanSpeech)), fun x speaks denies => denies (verity x speaks)⟩

/-- I.42. Augustine cites the Psalm against the claim that a creature prevented something the omnipotent will intended actually to bring about. SCTA pll1d42c3-d1e3516. -/
theorem an_opposing_creatures_will_cannot_defeat_a_divine_effect_which_the_psalm_affirms_is_accomplished {Person Work : Type}
    (opposes prevents : Person → Work → Prop)
    (wills accomplished possible : Work → Prop)
    (person : Person)
    (work : Work)
    (resolve : wills work)
    (resistance : opposes person work)
    (psalm : ∀ w, wills w → accomplished w)
    (actuality : ∀ w, accomplished w → possible w)
    (prevention : ∀ a w, prevents a w → ¬ accomplished w) :
    (∀ w, wills w → possible w) ∧ (opposes person work ∧ accomplished work ∧ ¬ prevents person work) ∧ ¬ (∀ a w, opposes a w → prevents a w) := by
  have scope := unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work wills accomplished possible psalm actuality
  have effect := psalm work resolve
  have unimpeded : ¬ prevents person work := fun blocks => prevention person work blocks effect
  exact ⟨scope.1, ⟨resistance, effect, unimpeded⟩, fun succeeds => unimpeded (succeeds person work resistance)⟩

/-- I.42. Lombard answers the restrictive reading of all by distinguishing unchosen possible works from sins which are neither willed nor within active power. SCTA pll1d42c3-d1e3618. -/
theorem a_possible_unchosen_order_and_an_impossible_fault_give_different_senses_of_not_willed {Work : Type}
    (simultaneous successive fault : Work)
    (possible chosen isFault : Work → Prop)
    (simultaneity : possible simultaneous)
    (history : chosen successive)
    (different : simultaneous ≠ successive)
    (oneOrder : ∀ x y, chosen x → chosen y → x = y)
    (evil : isFault fault)
    (perfection : ∀ w, isFault w → ¬ possible w)
    (efficacy : ∀ w, chosen w → possible w) :
    (¬ chosen simultaneous ∧ possible simultaneous) ∧ (¬ chosen fault ∧ ¬ possible fault) ∧ simultaneous ≠ fault ∧ ¬ (∀ w, ¬ chosen w → ¬ possible w) := by
  have refused := creating_in_stages_does_not_exclude_the_power_to_create_simultaneously simultaneous successive possible chosen simultaneity history different oneOrder
  have impossible := perfection fault evil
  exact ⟨⟨refused.1, simultaneity⟩, ⟨fun will => impossible (efficacy fault will), impossible⟩, (fun equal => impossible (equal ▸ simultaneity)), fun universal => universal simultaneous refused.1 simultaneity⟩

/-- I.42. The author distinguishes what God wills to be able to do from what he wills to come about. An unexercised alternative and the efficacy of willing an outcome fix the direction of inclusion. SCTA pll1d42c3-d1e3671. -/
theorem the_will_to_possess_power_can_extend_beyond_the_will_that_the_corresponding_work_occur {Work : Type}
    (alternative : Work)
    (wantsPower wantsOccurrence occurs canDo : Work → Prop)
    (ability : canDo alternative)
    (unperformed : ¬ occurs alternative)
    (endorsement : ∀ x, canDo x → wantsPower x)
    (efficacy : ∀ x, wantsOccurrence x → occurs x)
    (actuality : ∀ x, occurs x → canDo x) :
    (∀ x, wantsOccurrence x → wantsPower x) ∧ (wantsPower alternative ∧ ¬ wantsOccurrence alternative) ∧ ¬ (∀ x, wantsPower x → wantsOccurrence x) := by
  have possible := unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work wantsOccurrence occurs canDo efficacy actuality
  have endorsed := endorsement alternative ability
  have unchosen : ¬ wantsOccurrence alternative := fun h => unperformed (efficacy alternative h)
  exact ⟨(fun x h => endorsement x (possible.1 x h)), ⟨endorsed, unchosen⟩, fun converse => unchosen (converse alternative endorsed)⟩

/-- I.42. The quoted Enchiridion immediately distinguishes willing to permit a wrong from being unable to stop the wrongdoer. SCTA pll1d42c3-d1e3516. -/
theorem an_ability_to_prevent_a_permitted_wrong_distinguishes_permission_from_defeat_by_the_wrongdoer {Work : Type}
    (wrong : Work)
    (wronglyDone permitted permissionJust ableToPrevent externallyForced : Work → Prop)
    (wrongdoing : wronglyDone wrong)
    (permission : permitted wrong)
    (justice : ∀ x, permitted x → permissionJust x)
    (power : ∀ x, permitted x → ableToPrevent x)
    (constraint : ∀ x, externallyForced x → ¬ ableToPrevent x) :
    (wronglyDone wrong ∧ permissionJust wrong ∧ ableToPrevent wrong) ∧ ¬ externallyForced wrong ∧ ¬ (∀ x, wronglyDone x ∧ permitted x → externallyForced x) := by
  have capable := power wrong permission
  have free : ¬ externallyForced wrong := fun forced => constraint wrong forced capable
  exact ⟨⟨wrongdoing, justice wrong permission, capable⟩, free, fun all => free (all wrong ⟨wrongdoing, permission⟩)⟩

/-- I.42. What omnipotence cannot do to the meaning of true Son. SCTA pll1d42c1-d1e3507. -/
theorem the_true_son_named_by_scripture_cannot_be_only_called_son_by_a_decree_that_leaves_his_origin_absent {Person : Type}
    (son : Person)
    (witness trueSon fromFather : Person → Prop)
    (named : witness son)
    (truth : ∀ p, witness p → trueSon p)
    (generation : ∀ p, trueSon p → fromFather p) :
    (trueSon son ∧ fromFather son) ∧ ¬ (∃ p, witness p ∧ ¬ fromFather p) := by
  have genuine := truth son named
  exact ⟨⟨genuine,generation son genuine⟩,fun ⟨p,claim,denial⟩ => denial (generation p (truth p claim))⟩

/-- I.42. Why Ambrosiaster gives a reason for the order of creation. SCTA pll1d42c1-d1e3528. -/
theorem the_later_appearance_of_a_nobler_creature_suppresses_an_inference_from_priority_to_being_unmade {Order Being : Type}
    (together succession : Order)
    (first later : Being)
    (canDo chosen : Order → Prop)
    (prior nobler : Being → Being → Prop)
    (made : Being → Prop)
    (power : canDo together)
    (history : chosen succession)
    (alternatives : together ≠ succession)
    (one : ∀ x y, chosen x → chosen y → x = y)
    (order : prior first later)
    (dignity : nobler later first)
    (created : made first) :
    (canDo together ∧ ¬ chosen together) ∧ (prior first later ∧ nobler later first ∧ made first) ∧ ¬ (∀ x y, prior x y → ¬ made x) := by
  have choice := creating_in_stages_does_not_exclude_the_power_to_create_simultaneously together succession canDo chosen power history alternatives one
  exact ⟨⟨power,choice.1⟩,⟨order,dignity,created⟩,fun claim => claim first later order created⟩

/-- I.42. The one who brings about another’s walking or speech. SCTA pll1d42c2-d1e3506. -/
theorem giving_and_sustaining_a_creatures_bodily_activity_does_not_make_its_incorporeal_cause_the_bodily_subject {Agent Act : Type}
    (god : Agent)
    (walk speak : Act)
    (gives sustains causes performs hasOrgan : Agent → Act → Prop)
    (initial : gives god walk ∧ gives god speak)
    (actual : sustains god walk ∧ sustains god speak)
    (causal : ∀ p x, gives p x → sustains p x → causes p x)
    (bodily : ∀ p x, performs p x → hasOrgan p x)
    (incorporeal : ∀ x, ¬ hasOrgan god x) :
    (causes god walk ∧ ¬ performs god walk) ∧ (causes god speak ∧ ¬ performs god speak) ∧ ¬ (∀ x, causes god x → performs god x) := by
  have walkAct := bringing_about_a_bodily_action_does_not_require_having_its_organs god (fun p => causes p walk) (fun p => performs p walk) (fun p => hasOrgan p walk) (causal god walk initial.1 actual.1) (fun p => bodily p walk) (incorporeal walk)
  have speechAct := bringing_about_a_bodily_action_does_not_require_having_its_organs god (fun p => causes p speak) (fun p => performs p speak) (fun p => hasOrgan p speak) (causal god speak initial.2 actual.2) (fun p => bodily p speak) (incorporeal speak)
  exact ⟨walkAct,speechAct,fun claim => walkAct.2 (claim walk walkAct.1)⟩

/-- I.42. The list in Augustine’s sermon for the delivery of the Creed. SCTA pll1d42c2-d1e3539. -/
theorem the_possibility_of_a_defeat_or_an_unwanted_change_would_conflict_with_the_invulnerability_described_in_augustines_creed_sermon {Course : Type}
    (possible defeated unwillingChange secure : Course → Prop)
    (power : ∀ k, possible k → secure k)
    (loss : ∀ k, defeated k → ¬ secure k)
    (change : ∀ k, unwillingChange k → ¬ secure k) :
    (∀ k, possible k → ¬ defeated k ∧ ¬ unwillingChange k) ∧ ¬ (∃ k, possible k ∧ (defeated k ∨ unwillingChange k)) := by
  have safe : ∀ k, possible k → ¬ defeated k ∧ ¬ unwillingChange k := fun k ok => ⟨fun dh => loss k dh (power k ok),fun ch => change k ch (power k ok)⟩
  exact ⟨safe,fun ⟨k,ok,bad⟩ => bad.elim (safe k ok).1 (safe k ok).2⟩

/-- I.42. The two threats excluded by the definition. SCTA pll1d42c3-d1e3501. -/
theorem success_in_every_intended_work_and_immunity_to_corruption_exclude_two_distinct_kinds_of_vulnerability {Agent Work : Type}
    (god : Agent)
    (wills accomplished : Work → Prop)
    (blocks : Agent → Work → Prop)
    (corrupts : Agent → Agent → Prop)
    (vulnerable : Agent → Prop)
    (effective : ∀ x, wills x → accomplished x)
    (barrier : ∀ p x, blocks p x → ¬ accomplished x)
    (injury : ∀ p q, corrupts p q → vulnerable q)
    (immune : ¬ vulnerable god) :
    (∀ p x, wills x → ¬ blocks p x) ∧ (∀ p, ¬ corrupts p god) ∧ ¬ (∃ p x, wills x ∧ (blocks p x ∨ corrupts p god)) := by
  have unblocked : ∀ p x, wills x → ¬ blocks p x := fun p x w h => barrier p x h (effective x w)
  have unhurt : ∀ p, ¬ corrupts p god := fun p h => immune (injury p god h)
  exact ⟨unblocked,unhurt,fun ⟨p,x,w,h⟩ => h.elim (unblocked p x w) (unhurt p)⟩

/-- I.42. The scope of the saying assigned to On the Spirit and the Letter. SCTA pll1d42c3-d1e3537. -/
theorem the_human_divergence_between_willing_and_ability_in_augustines_discussion_of_faith_does_not_transfer_to_a_divine_decree {Work : Type}
    (one other : Work)
    (humanWill humanPower divineWill accomplished canDo : Work → Prop)
    (lacks : humanWill one ∧ ¬ humanPower one)
    (spares : humanPower other ∧ ¬ humanWill other)
    (effective : ∀ x, divineWill x → accomplished x)
    (actuality : ∀ x, accomplished x → canDo x) :
    (¬ (∀ x, humanWill x → humanPower x) ∧ ¬ (∀ x, humanPower x → humanWill x)) ∧ (∀ x, divineWill x → canDo x) ∧ ¬ (∃ x, divineWill x ∧ ¬ canDo x) := by
  have efficacy := unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work divineWill accomplished canDo effective actuality
  exact ⟨⟨fun claim => lacks.2 (claim one lacks.1),fun claim => spares.2 (claim other spares.1)⟩,efficacy.1,fun ⟨x,w,n⟩ => n (efficacy.1 x w)⟩

/-- I.42. The longer reading of the Latin creed homily. SCTA pll1d42c3-d1e3554. -/
theorem the_latin_creed_sermons_inability_to_deny_oneself_does_not_supply_a_counterinstance_to_the_psalms_claim_about_willed_works {Work : Type}
    (selfDenial : Work)
    (wills accomplished canDo : Work → Prop)
    (psalm : ∀ x, wills x → accomplished x)
    (actuality : ∀ x, accomplished x → canDo x)
    (fidelity : ¬ canDo selfDenial) :
    (∀ x, wills x → canDo x) ∧ ¬ wills selfDenial ∧ ¬ accomplished selfDenial ∧ ¬ (∀ x, canDo x) := by
  have all := unfrustrated_divine_willing_entails_the_power_to_perform_every_willed_work wills accomplished canDo psalm actuality
  exact ⟨all.1,fun w => fidelity (all.1 selfDenial w),fun occurred => fidelity (actuality selfDenial occurred),fun every => fidelity (every selfDenial)⟩

/-- I.42. Three things Peter may will. SCTA pll1d42c3-d1e3642. -/
theorem the_blessed_can_do_all_they_propose_to_do_themselves_while_desiring_anothers_salvation_beyond_their_power {Work : Type}
    (salvation : Work)
    (wantsPower intendsSelf desiresResult accomplished canDo : Work → Prop)
    (content : ∀ x, wantsPower x → canDo x)
    (conduct : ∀ x, intendsSelf x → accomplished x)
    (actuality : ∀ x, accomplished x → canDo x)
    (hope : desiresResult salvation)
    (limit : ¬ canDo salvation) :
    (∀ x, intendsSelf x → canDo x) ∧ (desiresResult salvation ∧ ¬ wantsPower salvation ∧ ¬ intendsSelf salvation) ∧ ¬ (∀ x, desiresResult x → canDo x) := by
  have counter :=  a_saints_wishes_for_his_own_power_do_not_make_him_omnipotent salvation wantsPower desiresResult canDo content hope limit
  have personal : ∀ x, intendsSelf x → canDo x := fun x hx => actuality x (conduct x hx)
  exact ⟨personal,⟨hope,fun h => limit (content salvation h),fun h => limit (personal salvation h)⟩,counter.2⟩

/-- I.42. Receiving the power one exercises naturally. SCTA pll1d42c3-d1e3651. -/
theorem the_sons_received_power_and_the_creatures_received_power_differ_as_to_identity_with_the_fathers_natural_power {Person Power : Type}
    (father son spirit angel : Person)
    (faculty : Person → Power)
    (own received underived : Person → Prop)
    (origin : received son ∧ received spirit ∧ received angel)
    (acts : own son ∧ own spirit)
    (distinct : ∀ p, underived p → ¬ received p)
    (unity : faculty son = faculty father ∧ faculty spirit = faculty father)
    (created : faculty angel ≠ faculty father) :
    (faculty son = faculty spirit ∧ faculty son ≠ faculty angel) ∧ (received angel ∧ own spirit) ∧ ¬ (∀ p, received p → faculty p ≠ faculty father) ∧ ¬ (∀ p, own p → underived p) ∧ ¬ underived spirit := by
  have earlier := acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself son own received underived acts.1 origin.1 distinct
  have different : faculty son ≠ faculty angel := fun eq => created (eq.symm.trans unity.1)
  exact ⟨⟨unity.1.trans unity.2.symm,different⟩,⟨origin.2.2,acts.2⟩,fun all => all son origin.1 unity.1,earlier,fun h => distinct spirit h origin.2.1⟩

/-- I.43. When an omission is required and when it is allowed. SCTA pll1d43c1-d1e3568. -/
theorem a_just_omission_entails_an_inability_to_do_the_work_only_under_the_opponents_further_exclusion_of_permitted_alternatives {Work : Type}
    (alternative : Work)
    (omitted lawfulToOmit mustOmit canDo : Work → Prop)
    (caseOmitted : omitted alternative)
    (lawful : lawfulToOmit alternative)
    (openWork : canDo alternative)
    (exclusion : ∀ x, mustOmit x → ¬ canDo x) :
    ¬ mustOmit alternative ∧ ¬ (∀ x, omitted x → lawfulToOmit x → mustOmit x) ∧ ((∀ x, omitted x → mustOmit x) → ∀ x, omitted x → ¬ canDo x) := by
  have free : ¬ mustOmit alternative := fun h => exclusion alternative h openWork
  exact ⟨free,fun rule => free (rule alternative caseOmitted lawful),fun req x skip => exclusion x (req x skip)⟩

/-- I.43. What a just person cannot do while remaining just. SCTA pll1d43c1-d1e3528. -/
theorem augustines_human_case_of_forfeiting_justice_and_the_address_to_lot_both_exclude_a_collapse_into_absolute_incapacity {Course Work : Type}
    (early : Work)
    (humanCase : Course)
    (attempt keepsJustice : Course → Prop)
    (withinPower justlyWilled underResolution : Work → Prop)
    (fall : attempt humanCase)
    (incompatible : ∀ k, attempt k → ¬ keepsJustice k)
    (power : withinPower early)
    (withheld : ¬ justlyWilled early)
    (resolution : ∀ x, underResolution x → justlyWilled x) :
    (¬ keepsJustice humanCase ∧ ¬ (∃ k, attempt k ∧ keepsJustice k)) ∧ (¬ underResolution early ∧ ¬ (∀ x, ¬ underResolution x → ¬ withinPower x)) := by
  have address := the_address_to_lot_exhibits_a_qualified_cannot_compatible_with_ability_in_power early withinPower justlyWilled underResolution power withheld resolution
  exact ⟨⟨incompatible humanCase fall,fun ⟨k,h,j⟩ => incompatible k h j⟩,address⟩

/-- I.43. A promise gives a particular ground of debt. SCTA pll1d43c1-d1e3571. -/
theorem a_debt_by_promise_can_bind_the_promised_work_without_binding_every_other_fitting_work {Work : Type}
    (pledge alternative : Work)
    (promised owed performed fitting : Work → Prop)
    (word : promised pledge)
    (binding : ∀ x, promised x → owed x)
    (faithful : ∀ x, owed x → performed x)
    (good : fitting alternative)
    (omitted : ¬ performed alternative) :
    (owed pledge ∧ performed pledge) ∧ (fitting alternative ∧ ¬ owed alternative ∧ ¬ promised alternative) ∧ ¬ (∀ x, fitting x → owed x) := by
  have other := conditional_justice_of_an_alternative_does_not_make_it_obligatory alternative fitting owed performed good omitted faithful
  exact ⟨⟨binding pledge word,faithful pledge (binding pledge word)⟩,⟨other.1,other.2,fun h => other.2 (binding alternative h)⟩,fun all => other.2 (all alternative other.1)⟩

/-- I.43. The repeated objection about a rational omission. SCTA pll1d43c1-d1e3583. -/
theorem the_masters_reply_to_the_second_reasoning_about_omissions_rejects_the_unique_rational_disposition_of_each_work {Order Ground Work : Type}
    (now other : Order)
    (item : Work)
    (ground : Order → Ground)
    (doesWork reasonToAct reasonToOmit : Order → Work → Prop)
    (unchanged : ground now = ground other)
    (present : doesWork now item)
    (absent : ¬ doesWork other item)
    (positive : ∀ k x, doesWork k x → reasonToAct k x)
    (negative : ∀ k x, ¬ doesWork k x → reasonToOmit k x) :
    (reasonToAct now item ∧ reasonToOmit other item) ∧ now ≠ other ∧ ¬ (∀ m n, ground m = ground n → ∀ x, doesWork m x ↔ doesWork n x) := by
  have different := one_enduring_rational_ground_can_admit_two_different_dispositions_of_the_same_work now other item ground doesWork unchanged present absent
  exact ⟨⟨positive now item present,negative other item absent⟩,different⟩

/-- I.43. The good work left undone and the evil that cannot be willed. SCTA pll1d43c1-d1e3627. -/
theorem augustines_inability_to_will_self_denial_and_the_masters_capacity_for_an_unwilled_good_have_different_objects {Work : Type}
    (good denial : Work)
    (canDo wantsCapacity wantsAct : Work → Prop)
    (openWork : canDo good)
    (endorses : ∀ x, canDo x → wantsCapacity x)
    (notChosen : ¬ wantsAct good)
    (truth : ¬ canDo denial)
    (efficacy : ∀ x, wantsAct x → canDo x) :
    (wantsCapacity good ∧ ¬ wantsAct good) ∧ (¬ wantsAct denial ∧ good ≠ denial) ∧ ¬ (∀ x, wantsCapacity x → wantsAct x) := by
  have old := willing_the_power_for_a_work_and_willing_the_work_differ_on_the_qualified_reading_of_augustine good canDo wantsCapacity wantsAct openWork endorses notChosen
  exact ⟨⟨old.1,notChosen⟩,⟨fun h => truth (efficacy denial h),fun eq => truth (eq ▸ openWork)⟩,old.2⟩

/-- I.43. Why the Confessions rules out corruption. SCTA pll1d43c1-d1e3630. -/
theorem the_three_ways_of_being_corrupted_considered_in_the_confessions_fail_for_distinct_reasons
    (corruption voluntary compelled unforeseen good overcome : Prop)
    (routes : corruption → voluntary ∨ compelled ∨ unforeseen)
    (choice : voluntary → good)
    (force : compelled → overcome)
    (loss : ¬ good)
    (power : ¬ overcome)
    (knowledge : ¬ unforeseen) :
    ¬ corruption ∧ ¬ voluntary ∧ ¬ compelled := by
  have own : ¬ voluntary := fun h => loss (choice h)
  have forced : ¬ compelled := fun h => power (force h)
  exact ⟨fun h => (routes h).elim own (fun rest => rest.elim forced knowledge),own,forced⟩

/-- I.43. What follows from the conditional about the angelic legions. SCTA pll1d43c1-d1e3655. -/
theorem abelards_conditional_on_the_efficacy_of_prayer_needs_a_possible_petition_to_yield_the_masters_two_unexercised_abilities {Person Work Course : Type}
    (son father : Person)
    (request provision : Work)
    (actual available : Course)
    (happens : Course → Person → Work → Prop)
    (answer : ∀ k, happens k son request → happens k father provision)
    (canAsk : happens available son request)
    (noAsk : ¬ happens actual son request)
    (noAid : ¬ happens actual father provision) :
    ((∃ x, (∃ k, happens k son x) ∧ ¬ happens actual son x) ∧ (∃ x, (∃ k, happens k father x) ∧ ¬ happens actual father x)) ∧ ((∀ k, k = actual → happens k son request → happens k father provision) ∧ ¬ (∃ k, k = actual ∧ happens k son request) ∧ ¬ (∃ k, k = actual ∧ happens k father provision)) := by
  have two := matthews_legions_supply_an_unexercised_ability_for_both_the_request_and_the_response son father request provision (fun p x => ∃ k, happens k p x) (happens actual) ⟨available,canAsk⟩ noAsk ⟨available,answer available canAsk⟩ noAid
  exact ⟨two,⟨fun k _ => answer k,fun ⟨_,rfl,h⟩ => noAsk h,fun ⟨_,rfl,h⟩ => noAid h⟩⟩

/-- I.43. Two unrealized examples in the letter to Marcellinus. SCTA pll1d43c1-d1e3670. -/
theorem the_legions_and_the_camel_counter_the_claim_that_every_divine_possibility_needs_an_accomplished_example {Work Occurrence : Type}
    (legions camel : Work)
    (possible performed : Work → Prop)
    (instanceOf : Occurrence → Work → Prop)
    (alternatives : possible legions ∧ possible camel)
    (unperformed : ¬ performed legions ∧ ¬ performed camel)
    (attestation : ∀ record x, instanceOf record x → performed x) :
    (¬ (∃ record, instanceOf record legions) ∧ ¬ (∃ record, instanceOf record camel)) ∧ ¬ (∀ x, possible x → ∃ record, instanceOf record x) ∧ (∃ x, possible x ∧ ¬ performed x) := by
  have first : ¬ ∃ record, instanceOf record legions := fun ⟨record,h⟩ => unperformed.1 (attestation record legions h)
  have second : ¬ ∃ record, instanceOf record camel := fun ⟨record,h⟩ => unperformed.2 (attestation record camel h)
  exact ⟨⟨first,second⟩,fun all => second (all camel alternatives.2),⟨legions,alternatives.1,unperformed.1⟩⟩

/-- I.43. Whose willing appears in the conditional about the two cities. SCTA pll1d43c1-d1e3688. -/
theorem the_two_persons_of_the_verb_in_the_enchiridion_put_different_conditions_on_the_same_possible_salvation {Case : Type}
    (first second : Case)
    (divineWill humanWill possibleSalvation : Case → Prop)
    (one : divineWill first ∧ ¬ humanWill first ∧ ¬ possibleSalvation first)
    (other : humanWill second ∧ ¬ divineWill second ∧ ¬ possibleSalvation second) :
    ((humanWill first → possibleSalvation first) ∧ ¬ (divineWill first → possibleSalvation first)) ∧ ((divineWill second → possibleSalvation second) ∧ ¬ (humanWill second → possibleSalvation second)) := by
  exact ⟨⟨fun h => (one.2.1 h).elim,fun h => one.2.2 (h one.1)⟩,⟨fun h => (other.2.1 h).elim,fun h => other.2.2 (h other.1)⟩⟩

/-- I.43. Lazarus in body and Judas in mind. SCTA pll1d43c1-d1e3711. -/
theorem the_explicit_contrast_of_body_and_mind_in_the_masters_example_preserves_the_inference_to_an_unperformed_work {Person Mode : Type}
    (lazarus judas : Person)
    (body mind : Mode)
    (canRaise raised : Person → Mode → Prop)
    (fact : raised lazarus body)
    (actuality : ∀ p m, raised p m → canRaise p m)
    (power : canRaise judas mind)
    (absence : ¬ raised judas mind)
    (respects : body ≠ mind) :
    (raised lazarus body ∧ canRaise lazarus body) ∧ (∃ m, canRaise judas m ∧ ¬ raised judas m) ∧ ¬ (∀ m, canRaise judas m → raised judas m) ∧ body ≠ mind := by
  have old := possible_restoration_of_judas_exceeds_actual_works mind (canRaise judas) (raised judas) power absence
  exact ⟨⟨fact,actuality lazarus body fact⟩,old.1,old.2,respects⟩

/-- I.43. The same signs and different hearers. SCTA pll1d43c1-d1e3688. -/
theorem the_counterfactual_repentance_of_tyre_and_sidon_and_the_unbelief_of_the_witnesses_refute_a_uniform_response_to_miracles {Order Audience : Type}
    (actual other : Order)
    (galilean phoenician : Audience)
    (signs repent : Order → Audience → Prop)
    (witness : signs actual galilean)
    (hardened : ¬ repent actual galilean)
    (hypothesis : signs other phoenician)
    (prediction : ∀ k, signs k phoenician → repent k phoenician)
    (withheld : ¬ signs actual phoenician) :
    (repent other phoenician ∧ actual ≠ other) ∧ ¬ (∀ k a, signs k a → repent k a) ∧ ¬ (∀ k a, signs k a → ¬ repent k a) := by
  have conversion := prediction other hypothesis
  exact ⟨⟨conversion,fun eq => withheld (eq.symm ▸ hypothesis)⟩,fun all => hardened (all actual galilean witness),fun none => none other phoenician hypothesis conversion⟩

/-- I.43. The good work that was never done. SCTA pll1d43c1-d1e3521. -/
theorem a_work_which_never_occurs_can_be_fitting_if_done_without_being_a_good_deed_in_actual_history {Order Time : Type}
    (actual other : Order)
    (occasion : Time)
    (occurs justAct : Order → Time → Prop)
    (omitted : ∀ t, ¬ occurs actual t)
    (realized : occurs other occasion)
    (fitting : ∀ k t, occurs k t → justAct k t)
    (instanceReq : ∀ k t, justAct k t → occurs k t) :
    (¬ (∃ t, justAct actual t) ∧ justAct other occasion) ∧ actual ≠ other := by
  exact ⟨⟨fun ⟨t,h⟩ => omitted t (instanceReq actual t h),fitting other occasion realized⟩,fun eq => omitted occasion (eq.symm ▸ realized)⟩

/-- I.43. A different object of an eternal decision. SCTA pll1d43c1-d1e3735. -/
theorem the_possible_justification_of_all_can_differ_from_actual_history_without_a_new_divine_decision_at_a_later_time {Order Time Person : Type}
    (actual other : Order)
    (one : Person)
    (justified : Order → Person → Prop)
    (decree : Order → Time → Prop)
    (counter : ¬ justified actual one)
    (universal : ∀ p, justified other p)
    (now : ∀ t, ¬ decree actual t)
    (eternal : ∀ t, decree other t) :
    (actual ≠ other ∧ ¬ (∀ p, justified actual p)) ∧ (∀ t, decree other t ∧ ¬ decree actual t) ∧ ¬ (∃ before after, ¬ decree other before ∧ decree other after) := by
  have timeless := a_different_eternal_willing_in_an_alternative_order_need_not_be_a_new_willing_within_that_order actual other decree now eternal
  exact ⟨⟨fun eq => counter (eq.symm ▸ universal one),fun all => counter (all one)⟩,timeless⟩

/-- I.44. Why the argument about envy turns on generation. SCTA pll1d44c1-d1e3515. -/
theorem the_dilemma_that_excludes_an_unequal_son_cannot_identify_every_created_work_with_the_divine_goodness {Person : Type}
    (son creature : Person)
    (equalNature fromSubstance : Person → Prop)
    (able refuses envious : Prop)
    (failure : ¬ equalNature son → ¬ able ∨ refuses)
    (power : able)
    (envyTest : refuses → envious)
    (good : ¬ envious)
    (origin : fromSubstance son)
    (condition : ∀ p, equalNature p → fromSubstance p)
    (created : ¬ fromSubstance creature) :
    (equalNature son ∧ fromSubstance son) ∧ ¬ equalNature creature ∧ ¬ (∀ p, ¬ envious → equalNature p) := by
  have equality := unequal_generation_would_imply_weakness_or_envy able refuses envious (equalNature son) failure power envyTest good
  have distinct : ¬ equalNature creature := fun h => created (condition creature h)
  exact ⟨⟨equality,origin⟩,distinct,fun all => distinct (all creature good)⟩

/-- I.44. The power and the will in Augustine’s example. SCTA pll1d44c1-d1e3538. -/
theorem the_master_adds_inability_to_sin_where_augustine_compares_a_nature_that_never_wills_sin_with_one_that_resists_it {Person : Type}
    (confirmed resisting : Person)
    (canSin willsSin sins : Person → Prop)
    (immunity : ¬ canSin confirmed)
    (inclination : ¬ willsSin confirmed)
    (power : canSin resisting)
    (resistance : ¬ willsSin resisting)
    (voluntary : ∀ p, sins p → canSin p ∧ willsSin p) :
    (¬ sins confirmed ∧ ¬ sins resisting) ∧ (¬ willsSin confirmed ∧ ¬ willsSin resisting) ∧ confirmed ≠ resisting ∧ ¬ (∀ p, ¬ willsSin p → ¬ canSin p) := by
  have first : ¬ sins confirmed := fun h => immunity (voluntary confirmed h).1
  have second : ¬ sins resisting := fun h => resistance (voluntary resisting h).2
  exact ⟨⟨first,second⟩,⟨inclination,resistance⟩,fun eq => immunity (eq.symm ▸ power),fun all => all resisting resistance power⟩

/-- I.44. A comparison of kinds and a comparison of individuals. SCTA pll1d44c1-d1e3538. -/
theorem creating_only_members_of_the_better_kind_removes_the_lower_kind_even_if_the_number_of_individuals_increases {Member Kind : Type}
    (first second : Member)
    (higher lower : Kind)
    (belongs : Member → Kind)
    (mixed uniform : Member → Prop)
    (one : mixed first ∧ belongs first = higher)
    (two : mixed second ∧ belongs second = lower)
    (distinct : higher ≠ lower)
    (onlyHigh : ∀ x, uniform x → belongs x = higher) :
    ((∃ x, mixed x ∧ belongs x = higher) ∧ (∃ x, mixed x ∧ belongs x = lower)) ∧ ¬ (∃ x, uniform x ∧ belongs x = lower) ∧ ¬ (∀ k, (∃ x, mixed x ∧ belongs x = k) → ∃ x, uniform x ∧ belongs x = k) := by
  have missing : ¬ ∃ x, uniform x ∧ belongs x = lower := fun ⟨x,h,low⟩ => distinct ((onlyHigh x h).symm.trans low)
  exact ⟨⟨⟨first,one⟩,⟨second,two⟩⟩,missing,fun all => missing (all lower ⟨second,two⟩)⟩

/-- I.44. Three rankings of a creature and the wisdom of the maker. SCTA pll1d44c1-d1e3567. -/
theorem a_better_equal_or_lesser_quality_of_the_product_is_compatible_with_one_wisdom_in_its_making {Work Manner : Type}
    (actual better peer worse : Work)
    (superior : Work → Work → Prop)
    (rank : Work → Nat)
    (wisdom : Work → Manner)
    (perfect : Manner)
    (above : superior better actual)
    (below : superior actual worse)
    (strict : ∀ x, ¬ superior x x)
    (oneWisdom : ∀ x, wisdom x = perfect)
    (different : peer ≠ actual)
    (equalRank : rank peer = rank actual) :
    (better ≠ actual ∧ wisdom better = wisdom actual) ∧ (peer ≠ actual ∧ rank peer = rank actual ∧ wisdom peer = wisdom actual) ∧ (actual ≠ worse ∧ wisdom actual = wisdom worse) := by
  have high := better_effect_does_not_require_a_better_manner actual better superior wisdom perfect above strict oneWisdom
  have low := better_effect_does_not_require_a_better_manner worse actual superior wisdom perfect below strict oneWisdom
  exact ⟨high,⟨different,equalRank,(oneWisdom peer).trans (oneWisdom actual).symm⟩,low⟩

/-- I.44. The sign of love and the recovery of hope. SCTA pll1d44c1-d1e3570. -/
theorem the_display_of_prior_love_provides_a_reason_for_the_fitness_of_the_incarnation_as_a_remedy_for_despair {Means : Type}
    (incarnation alternative : Means)
    (possible better sharesMortality showsLove supportsHope : Means → Prop)
    (separate : alternative ≠ incarnation)
    (feasible : possible alternative)
    (fit : ∀ r, possible r → ¬ better r)
    (assumption : sharesMortality incarnation)
    (manifest : ∀ r, sharesMortality r → showsLove r)
    (remedy : ∀ r, showsLove r → supportsHope r) :
    (showsLove incarnation ∧ supportsHope incarnation) ∧ (∃ r, possible r ∧ r ≠ incarnation) ∧ ¬ (∃ r, possible r ∧ better r) := by
  have other := the_most_fitting_means_of_healing_need_not_be_the_only_possible_means incarnation alternative possible better separate feasible fit
  have love := manifest incarnation assumption
  exact ⟨⟨love,remedy incarnation love⟩,other⟩

/-- I.44. The same incarnation as a numerically identifiable event. SCTA pll1d44c2-d1e3509. -/
theorem one_incarnation_already_accomplished_and_a_further_possible_assumption_would_be_numerically_different_events {Event Person Time : Type}
    (first byFather fresh : Event)
    (son father : Person)
    (past later : Time)
    (subject : Event → Person)
    (occasion : Event → Time)
    (possible : Event → Prop)
    (original : subject first = son ∧ occasion first = past)
    (another : subject byFather = father)
    (distinct : son ≠ father)
    (date : occasion fresh = later)
    (times : past ≠ later)
    (available : possible byFather) :
    (first ≠ byFather ∧ first ≠ fresh) ∧ (∃ e, possible e ∧ e ≠ first) ∧ ¬ (∀ e, possible e → subject e = son) := by
  have different : first ≠ byFather := fun eq => distinct (original.1.symm.trans ((congrArg subject eq).trans another))
  have when : first ≠ fresh := fun eq => times (original.2.symm.trans ((congrArg occasion eq).trans date))
  exact ⟨⟨different,when⟩,⟨byFather,available,Ne.symm different⟩,fun all => distinct ((all byFather available).symm.trans another)⟩

/-- I.44. Today, yesterday, and the particular act of reading. SCTA pll1d44c2-d1e3513. -/
theorem saying_today_on_consecutive_days_changes_the_object_of_the_reading_claim_while_saying_yesterday_later_preserves_it {Expression Event Day Power : Type}
    (early pastWords repeated : Expression)
    (reading : Event)
    (firstDay nextDay : Day)
    (names : Expression → Event)
    (dated : Event → Day)
    (power : Event → Power)
    (initial : names early = reading)
    (retrospect : names pastWords = reading)
    (words : early ≠ pastWords)
    (firstDate : dated reading = firstDay)
    (newDate : dated (names repeated) = nextDay)
    (distinct : firstDay ≠ nextDay) :
    (early ≠ pastWords ∧ power (names early) = power (names pastWords)) ∧ names early ≠ names repeated ∧ names pastWords ≠ names repeated := by
  have retained := the_same_resurrection_under_different_tenses_has_one_object_of_power early pastWords reading names power initial retrospect words
  have different : reading ≠ names repeated := fun eq => distinct (firstDate.symm.trans ((congrArg dated eq).trans newDate))
  exact ⟨retained,fun eq => different (initial.symm.trans eq),fun eq => different (retrospect.symm.trans eq)⟩

/-- I.44. Having acted and retaining the power to act. SCTA pll1d44c2-d1e3513. -/
theorem having_performed_a_work_and_retaining_the_power_which_performed_it_are_distinct_in_a_creature_who_has_lost_sight {Agent : Type}
    (human god : Agent)
    (acted onceAble ableNow : Agent → Prop)
    (history : acted human ∧ acted god)
    (exercise : ∀ p, acted p → onceAble p)
    (lost : ¬ ableNow human)
    (permanence : onceAble god → ableNow god) :
    (onceAble human ∧ ¬ ableNow human) ∧ (onceAble god ∧ ableNow god) ∧ ¬ (∀ p, acted p → ableNow p) := by
  have before := exercise god history.2
  exact ⟨⟨exercise human history.1,lost⟩,⟨before,permanence before⟩,fun all => lost (all human history.1)⟩

end Lombard
