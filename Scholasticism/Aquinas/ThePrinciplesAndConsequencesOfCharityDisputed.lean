import Scholasticism.Aquinas.TruthStewardshipAndOccasionsOfHarmDisputed
import Scholasticism.Aquinas.CharityPrecepts
import Scholasticism.Aquinas.MoralDecalogue

namespace Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed

/-- II-II.44.1, arg. 1. The objector says charity gives form to the acts commanded under other virtues and assumes that a mode cannot fall under any precept. -/
theorem the_objection_from_charitys_role_as_form_takes_exclusion_of_a_mode_from_one_precept_as_universal
    {A : Type}
    (modeOfOtherAct commanded : A → Prop)
    (love : A)
    (form : modeOfOtherAct love)
    (generalization : ∀ a, modeOfOtherAct a → ¬ commanded a) :
    ¬ commanded love := generalization love form

/-- II-II.44.1, arg. 2. The objector invokes the freedom of the Spirit and treats necessity of precept as incompatible with acting freely through charity. -/
theorem the_objection_from_second_corinthians_requires_every_obligation_to_exclude_freedom
    {A : Type}
    (freeSpirit imposed : A → Prop)
    (loving : A)
    (corinthians : freeSpirit loving)
    (opposition : ∀ a, imposed a → ¬ freeSpirit a) :
    ¬ imposed loving := fun h => opposition loving h corinthians

/-- II-II.44.1, arg. 3. The objection expects the greatest subject of precept to be numbered separately among the Ten Commandments. -/
theorem the_absence_of_separate_numbering_in_the_decalogue_tells_against_a_principal_precept_only_under_a_listing_assumption
    {C : Type}
    (separatelyNumbered principal : C → Prop)
    (charity : C)
    (absence : ¬ separatelyNumbered charity)
    (expectation : ∀ c, principal c → separatelyNumbered c) :
    ¬ principal charity := fun h => absence (expectation charity h)

/-- II-II.44.1, s. c.. The contrary argument identifies love among the requirements named in Deuteronomy 10, then applies the account of a precept as binding what is required. -/
theorem deuteronomys_requirement_to_love_god_falls_under_the_account_of_a_divine_precept
    {A : Type}
    (requiredByGod underPrecept : A → Prop)
    (love : A)
    (deuteronomy : requiredByGod love)
    (definition : ∀ a, requiredByGod a → underPrecept a) :
    underPrecept love := definition love deuteronomy

/-- II-II.44.1, ad 1. Aquinas invokes the earlier treatise on law and uses the command of filial honor to distinguish the action required under one command from charity commanded in its own right. -/
theorem honoring_a_parent_can_meet_its_particular_requirement_while_falling_short_of_the_distinct_precept_of_charity
    {A : Type}
    (honors meetsHonor hasCharity meetsCharity : A → Prop)
    (act : A)
    (deed : honors act)
    (filialPrecept : ∀ a, honors a → meetsHonor a)
    (absence : ¬ hasCharity act)
    (lovePrecept : ∀ a, meetsCharity a → hasCharity a) :
    meetsHonor act ∧ ¬ meetsCharity act := Aquinas.MoralDecalogue.the_precept_of_charity_differs_from_a_particular_duty honors meetsHonor hasCharity meetsCharity act deed filialPrecept absence lovePrecept

/-- II-II.44.1, ad 2. The reply distinguishes an externally compelled act from an obligation fulfilled through the agent’s own will, as the love commanded here requires. -/
theorem a_precept_fulfilled_through_the_persons_own_will_provides_a_case_of_obligation_compatible_with_freedom
    {A : Type}
    (underObligation freelyWilled fulfillsLove : A → Prop)
    (act : A)
    (command : underObligation act)
    (fulfilled : fulfillsLove act)
    (willing : ∀ a, fulfillsLove a → freelyWilled a) :
    ∃ a, underObligation a ∧ freelyWilled a := ⟨act, command, willing act fulfilled⟩

/-- II-II.44.1, ad 3. Aquinas treats love as included in the ordered purpose of each commandment. An end common to all ten need not appear as an eleventh item. -/
theorem an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry
    {C E : Type}
    (numbered : C → Prop)
    (isEndOf : E → C → Prop)
    (charity : E)
    (first second : C)
    (two : numbered first ∧ numbered second)
    (endRule : ∀ c, numbered c → isEndOf charity c) :
    isEndOf charity first ∧ isEndOf charity second := ⟨endRule first two.1, endRule second two.2⟩

/-- II-II.44.2, arg. 1. The objection grants one virtue of charity and supposes the corresponding direction admits at most one precept. -/
theorem the_objection_from_one_virtue_infers_one_command_only_by_identifying_precepts_whenever_they_direct_to_one_virtue
    {C V : Type}
    (directsTo : C → V)
    (first second : C)
    (charity : V)
    (sameVirtue : directsTo first = charity ∧ directsTo second = charity)
    (injectiveRule : ∀ a b, directsTo a = directsTo b → a = b) :
    first = second := injectiveRule first second (sameVirtue.1.trans sameVirtue.2.symm)

/-- II-II.44.2, arg. 2. Augustine on loving God in the neighbor supplies unity of end. The objection takes the command about that end as a sufficient explicit lesson for all learners. -/
theorem the_objection_from_augustine_requires_direction_to_the_same_end_to_make_every_further_express_precept_superfluous
    {P : Type}
    (directedToGod needsFurtherLesson : P → Prop)
    (learner : P)
    (firstCommand : directedToGod learner)
    (proposedSufficiency : ∀ p, directedToGod p → ¬ needsFurtherLesson p) :
    ¬ needsFurtherLesson learner := proposedSufficiency learner firstCommand

/-- II-II.44.2, arg. 3. The objection interprets Luke 14 without the previously introduced distinction of the natural relationship and the possible obstacle to discipleship. -/
theorem the_objection_from_luke_reads_the_command_about_relatives_as_a_case_of_love_of_god_without_love_of_neighbor
    {P : Type}
    (lovesGod lovesNeighbor : P → Prop)
    (disciple : P)
    (divineLove : lovesGod disciple)
    (unrestrictedReading : ¬ lovesNeighbor disciple) :
    ¬ (∀ p, lovesGod p → lovesNeighbor p) := fun h => unrestrictedReading (h disciple divineLove)

/-- II-II.44.2, arg. 4. The objection appeals to Romans 13 on fulfillment of the law and takes the scope of fulfillment as settling what must be taught explicitly. -/
theorem the_objection_from_romans_moves_from_fulfillment_by_neighbor_love_to_the_sufficiency_of_one_express_lesson
    {C : Type}
    (expressesFulfillment sufficientAlone : C → Prop)
    (neighborPrecept : C)
    (romans : expressesFulfillment neighborPrecept)
    (pedagogicalTransfer : ∀ c, expressesFulfillment c → sufficientAlone c) :
    sufficientAlone neighborPrecept := pedagogicalTransfer neighborPrecept romans

/-- II-II.44.2, s. c.. The opposing text in First John 4 directs the person who loves God also to love a brother. The formalization distinguishes this normative relation from simple factual co-occurrence. -/
theorem first_johns_command_makes_love_of_the_brother_an_express_requirement_for_the_one_who_loves_god
    {P : Type}
    (lovesGod owesLoveOfBrother : P → Prop)
    (believer : P)
    (love : lovesGod believer)
    (john : ∀ p, lovesGod p → owesLoveOfBrother p) :
    owesLoveOfBrother believer := john believer love

/-- II-II.44.2, ad 1. The reply counts precepts in relation to the acts of a virtue and takes love of neighbor as ordered to the love of God. -/
theorem one_virtue_can_direct_two_distinct_acts_to_one_end_without_identifying_the_acts
    {A V : Type}
    (virtueOf : A → V)
    (orderedTo : A → A → Prop)
    (neighbor divine : A)
    (charity : V)
    (virtuousActs : virtueOf neighbor = charity ∧ virtueOf divine = charity)
    (endOfLove : orderedTo neighbor divine)
    (strict : ∀ a, ¬ orderedTo a a) :
    virtueOf neighbor = virtueOf divine ∧ neighbor ≠ divine := ⟨virtuousActs.1.trans virtuousActs.2.symm, fun h => strict divine (h ▸ endOfLove)⟩

/-- II-II.44.2, ad 2. The reply appeals to the distinction between an end and what is ordered to it. In the finite teaching model from the response, both precepts are derivable although the original lesson omitted an explicit statement of the neighbor precept. -/
theorem both_precepts_can_belong_to_the_deductive_teaching_even_when_only_one_was_stated_as_a_principle :
    (∀ p, Aquinas.CharityPrecepts.InTeaching p) ∧
      ¬ (∀ p, Aquinas.CharityPrecepts.Presented p) := by
  have earlier := Aquinas.CharityPrecepts.a_consequence_of_a_precept_need_not_have_been_expressly_presented
  constructor
  · intro p
    cases p with
    | loveGod => exact .stated rfl
    | loveNeighbor => exact earlier.1
  · intro everything
    exact earlier.2 (everything .loveNeighbor)

/-- II-II.44.2, ad 3. Aquinas locates the goodness of the means in its ordering to the end, and judges departure from that means under the same relation. -/
theorem the_relevant_disorder_in_leaving_a_means_is_measured_by_its_relation_to_the_end
    {A : Type}
    (abandonsNecessaryMeans departsFromEnd disorderedHere : A → Prop)
    (act : A)
    (omission : abandonsNecessaryMeans act)
    (relation : ∀ a, abandonsNecessaryMeans a → departsFromEnd a)
    (norm : ∀ a, departsFromEnd a → disorderedHere a) :
    disorderedHere act := norm act (relation act omission)

/-- II-II.44.2, ad 4. The reply gives two senses of inclusion, the end in the means and the means within the precept of the end. Distinction of pedagogical presentation persists. -/
theorem including_an_end_in_a_means_does_not_require_the_two_precepts_to_be_the_same_item_in_instruction
    {C : Type}
    (containsInVirtue : C → C → Prop)
    (god neighbor : C)
    (firstSense : containsInVirtue god neighbor)
    (secondSense : containsInVirtue neighbor god)
    (distinctLessons : god ≠ neighbor) :
    ∃ x y, x ≠ y ∧ containsInVirtue x y ∧ containsInVirtue y x := ⟨god, neighbor, distinctLessons, firstSense, secondSense⟩

/-- II-II.44.3, arg. 1. The objector moves from four objects of charity to four precepts. The instance of self and body isolates the assumption that the assigning map distinguishes each distinct object. -/
theorem a_distinct_precept_for_each_object_would_require_distinct_precepts_for_loving_oneself_and_ones_body
    {O C : Type}
    (assigned : O → C)
    (self body : O)
    (objects : self ≠ body)
    (distinction : ∀ x y, assigned x = assigned y → x = y) :
    assigned self ≠ assigned body := fun h => objects (distinction self body h)

/-- II-II.44.3, arg. 2. The objector argues from the plurality of charity’s acts and assumes every act of that virtue needs a further principal command. -/
theorem the_objection_from_joy_peace_and_beneficence_requires_separate_principal_commands_for_consequences_of_love
    {A : Type}
    (actOfCharity needsPrincipalCommand : A → Prop)
    (joy peace benefit : A)
    (acts : actOfCharity joy ∧ actOfCharity peace ∧ actOfCharity benefit)
    (enumeration : ∀ a, actOfCharity a → needsPrincipalCommand a) :
    needsPrincipalCommand joy ∧ needsPrincipalCommand peace ∧ needsPrincipalCommand benefit := ⟨enumeration joy acts.1, enumeration peace acts.2.1, enumeration benefit acts.2.2⟩

/-- II-II.44.3, arg. 3. The objection distinguishes doing good and avoiding evil and supposes the affirmative precept cannot already include the negative in its consequences. -/
theorem the_objection_from_positive_and_negative_precepts_requires_every_prohibition_to_be_separately_counted
    {C : Type}
    (affirmative excludesEvil : C → Prop)
    (love : C)
    (positive : affirmative love)
    (separation : ∀ c, affirmative c → ¬ excludesEvil c) :
    ¬ excludesEvil love := separation love positive

/-- II-II.44.3, s. c.. The contrary text in Matthew 22 speaks of the Law and the Prophets depending on the two commandments. Applying its claim to both gives the stated common dependence. -/
theorem matthews_twofold_command_is_read_as_a_common_ground_for_law_and_prophets
    {T : Type}
    (belongsToLawOrProphets dependsOnTwo : T → Prop)
    (lawText propheticText : T)
    (corpus : belongsToLawOrProphets lawText ∧ belongsToLawOrProphets propheticText)
    (matthew : ∀ t, belongsToLawOrProphets t → dependsOnTwo t) :
    dependsOnTwo lawText ∧ dependsOnTwo propheticText := ⟨matthew lawText corpus.1, matthew propheticText corpus.2⟩

/-- II-II.44.3, ad 1. Augustine’s observation about love of self and body concerns their presence. Aquinas distinguishes that presence from loving them with a due order. -/
theorem natural_self_love_can_remain_present_while_its_mode_still_requires_ordering
    {P : Type}
    (lovesSelf lovesBody lovesInOrder : P → Prop)
    (person : P)
    (nature : lovesSelf person ∧ lovesBody person)
    (possibleDefect : ¬ lovesInOrder person) :
    ¬ (∀ p, lovesSelf p → lovesBody p → lovesInOrder p) := fun h => possibleDefect (h person nature.1 nature.2)

/-- II-II.44.3, ad 2. Aquinas cites Philippians on joy, Hebrews on peace, and Galatians on beneficence. The reading combines their explicit specification with the account of love as a source of these effects. -/
theorem three_scriptural_precepts_can_express_separately_three_consequences_of_the_same_act_of_love
    {A : Type}
    (entersAsEffect explicitlyCommanded : A → Prop)
    (joy peace beneficence : A)
    (effects : entersAsEffect joy ∧ entersAsEffect peace ∧ entersAsEffect beneficence)
    (philippians : explicitlyCommanded joy)
    (hebrews : explicitlyCommanded peace)
    (galatians : explicitlyCommanded beneficence) :
    (entersAsEffect joy ∧ explicitlyCommanded joy) ∧ (entersAsEffect peace ∧ explicitlyCommanded peace) ∧ (entersAsEffect beneficence ∧ explicitlyCommanded beneficence) := ⟨⟨effects.1, philippians⟩, ⟨effects.2.1, hebrews⟩, ⟨effects.2.2, galatians⟩⟩

/-- II-II.44.3, ad 3. The reply lists five specific prohibitions. The case of Leviticus 19 illustrates how a consequence of affirmative love can also receive separate negative expression. -/
theorem an_affirmative_requirement_can_exclude_hatred_as_a_consequence_while_leviticus_also_names_it_expressly
    {P : Type}
    (fulfillsLove hatesBrother : P → Prop)
    (hatredExplicitlyForbidden : Prop)
    (opposites : ∀ p, fulfillsLove p → ¬ hatesBrother p)
    (leviticus : hatredExplicitlyForbidden) :
    (∀ p, fulfillsLove p → ¬ hatesBrother p) ∧ hatredExplicitlyForbidden := ⟨opposites, leviticus⟩

end Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed
