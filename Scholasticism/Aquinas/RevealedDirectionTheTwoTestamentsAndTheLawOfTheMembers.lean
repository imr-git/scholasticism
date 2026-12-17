import Scholasticism.Aquinas.AnEternalRuleAndItsParticipationInPracticalReason

namespace Aquinas.RevealedDirectionTheTwoTestamentsAndTheLawOfTheMembers

/-- I-II.91.4, arg. 1. Natural law participates in eternal law and human law derives from it. From this the objection infers that sufficient divine direction is already present at that level. -/
theorem derivation_from_an_already_divine_rule_excludes_further_revelation_only_if_the_participation_is_exhaustive
    {N : Type}
    (natural : N)
    (participates sufficientForEveryEnd : N → Prop)
    (needsFurther : Prop)
    (derivation : participates natural)
    (exhaustive : ∀ n, participates n → sufficientForEveryEnd n)
    (complete : sufficientForEveryEnd natural → ¬ needsFurther) :
    ¬ needsFurther := complete (exhaustive natural derivation)

/-- I-II.91.4, ad 1. Aquinas qualifies natural participation by the capacity of human nature. His earlier conclusion about the supernatural end excludes the merely natural option while preserving the natural rule as a genuine participation. -/
theorem a_higher_direction_to_glory_can_be_needed_even_with_a_genuine_participation_proportioned_to_human_nature
    {R : Type}
    (naturalRule higherRule : R)
    (directsToGlory merelyNatural revealed participates : R → Prop)
    (natural : merelyNatural naturalRule ∧ participates naturalRule)
    (endOfLife : directsToGlory higherRule)
    (proportion : ∀ x, merelyNatural x → ¬ directsToGlory x)
    (alternatives : merelyNatural higherRule ∨ revealed higherRule) :
    (participates naturalRule ∧ ¬ directsToGlory naturalRule) ∧ (revealed higherRule ∧ naturalRule ≠ higherRule) := by
  have revelation := Aquinas.MoralKindsOfLaw.revealed_direction_is_needed_for_the_supernatural_end directsToGlory merelyNatural revealed higherRule endOfLife proportion alternatives
  have h := proportion naturalRule natural.1
  exact ⟨⟨natural.2,h⟩,revelation,fun e => h (e ▸ endOfLife)⟩

/-- I-II.91.4, arg. 2. God leaves the person in the hand of counsel. The objection takes the subject’s exercise of reason as sufficient independently of the origin and scope of the principles reasoning uses. -/
theorem self_counsel_in_sirach_excludes_revealed_guidance_only_if_self_governance_is_exhaustive
    {P : Type}
    (human : P)
    (counsels usesOwnReason needsRevealedPrinciples : P → Prop)
    (sirach : counsels human)
    (inquiry : ∀ p, counsels p → usesOwnReason p)
    (selfSufficiency : ∀ p, usesOwnReason p → ¬ needsRevealedPrinciples p) :
    ¬ needsRevealedPrinciples human := selfSufficiency human (inquiry human sirach)

/-- I-II.91.4, ad 2. Counsel is an inquiry requiring principles. If a question of the higher end requires a principle beyond those naturally available, its use leaves the activity of counsel fully human. -/
theorem reasoning_in_ones_own_counsel_can_depend_on_an_added_principle_whose_content_exceeds_natural_precepts
    {P Q : Type}
    (person : P)
    (principle : Q)
    (counsels : P → Prop)
    (requires uses : P → Q → Prop)
    (natural revealed : Q → Prop)
    (sirach : counsels person)
    (endRule : requires person principle)
    (necessary : ∀ p q, counsels p → requires p q → uses p q)
    (beyond : ¬ natural principle)
    (sources : natural principle ∨ revealed principle) :
    counsels person ∧ (uses person principle ∧ revealed principle) ∧ ¬ (∀ q, uses person q → natural q) := by
  have h := necessary person principle sirach endRule
  exact ⟨sirach,⟨h,sources.resolve_left beyond⟩,fun all => beyond (all principle h)⟩

/-- I-II.91.4, arg. 3. Human nature is deemed more capable than animal nature, and the latter does not require a further law. The transfer requires that the greater intrinsic capacity suffice for the higher subject’s assigned end as well. -/
theorem the_analogy_from_natural_direction_in_animals_requires_equal_proportion_of_the_intended_ends
    {P : Type}
    (human animal : P)
    (moreCapable : P → P → Prop)
    (naturallySufficient : P → Prop)
    (comparison : moreCapable human animal)
    (instinct : naturallySufficient animal)
    (transfer : ∀ p q, moreCapable p q → naturallySufficient q → naturallySufficient p) :
    naturallySufficient human := transfer human animal comparison instinct

/-- I-II.91.4, ad 3. The reply distinguishes capacity considered by itself from its proportion to the end. The animal comparison lacks the crucial premise that both final goods are within natural power. -/
theorem a_naturally_attainable_end_in_the_animal_does_not_supply_a_parallel_to_eternal_beatitude_in_man
    {P E : Type}
    (animal human : P)
    (animalGood beatitude : E)
    (appointed reachableByNature : P → E → Prop)
    (beast : appointed animal animalGood ∧ reachableByNature animal animalGood)
    (humanity : appointed human beatitude ∧ ¬ reachableByNature human beatitude) :
    (appointed animal animalGood ∧ reachableByNature animal animalGood) ∧ (appointed human beatitude ∧ ¬ reachableByNature human beatitude) ∧ ¬ (∀ p e, appointed p e → reachableByNature p e) := ⟨beast,humanity,fun all => humanity.2 (all human beatitude humanity.1)⟩

/-- I-II.91.4, s. c.. The psalm asks the Lord to set a law in the way of his ordinances. Interpreted as a fitting prayer for guidance, it witnesses the request for divine instruction from within an agent’s own act of petition. -/
theorem davids_request_for_a_divine_law_expresses_a_dependence_on_instruction_from_the_addressee_of_the_psalm
    {P : Type}
    (david lord : P)
    (asksForLaw looksForInstruction : P → P → Prop)
    (psalm : asksForLaw david lord)
    (interpretation : ∀ p q, asksForLaw p q → looksForInstruction p q) :
    ∃ p, asksForLaw p lord ∧ looksForInstruction p lord := ⟨david,psalm,interpretation david lord psalm⟩

/-- I-II.91.4, co.. Aquinas adds three grounds to the supernatural end. Judgments on contingent matters can disagree; hidden interior acts exceed the reach of a human judge; forbidding every ill can damage a good needed for shared life. Each has its own witness here. -/
theorem disagreement_hidden_motives_and_the_cost_of_prohibiting_every_fault_supply_three_further_reasons_for_revealed_direction
    {C : Type}
    (dispute intention toleratedEvil : C)
    (affirms denies visible rightlyJudgeable needsOrder evil canForbidWithoutLoss : C → Prop)
    (judgments : affirms dispute ∧ denies dispute)
    (interior : needsOrder intention ∧ ¬ visible intention)
    (jurisdiction : ∀ c, rightlyJudgeable c → visible c)
    (civic : evil toleratedEvil ∧ ¬ canForbidWithoutLoss toleratedEvil) :
    (∃ c, affirms c ∧ denies c) ∧ (∃ c, needsOrder c ∧ ¬ rightlyJudgeable c) ∧ ¬ (∀ c, evil c → canForbidWithoutLoss c) := ⟨⟨dispute,judgments⟩,⟨intention,interior.1,fun h => interior.2 (jurisdiction intention h)⟩,fun all => civic.2 (all toleratedEvil civic.1)⟩

/-- I-II.91.5, arg. 1. The Psalm supplies one divine ruler. The uniqueness claim about the law requires an additional principle equating ordinances of that ruler. -/
theorem one_divine_king_for_all_the_earth_yields_a_single_code_only_if_each_king_can_govern_his_realm_by_one_stage_of_law_alone
    {R L : Type}
    (god : R)
    (oldLaw newLaw : L)
    (ruler : L → R)
    (king : ruler oldLaw = god ∧ ruler newLaw = god)
    (uniqueness : ∀ a b, ruler a = ruler b → a = b) :
    oldLaw = newLaw := uniqueness oldLaw newLaw (king.1.trans king.2.symm)

/-- I-II.91.5, ad 1. Aquinas’s comparison separates the identity of the author from the differing capacity of those being taught. His account requires an earlier rule adapted to a child and a later rule suited to a more mature recipient. -/
theorem a_single_householder_can_give_different_commands_as_the_children_in_his_charge_mature
    {R L S : Type}
    (master : R)
    (first later : L)
    (child mature : S)
    (ruler : L → R)
    (suitedTo : L → S)
    (one : ruler first = master ∧ ruler later = master)
    (teaching : suitedTo first = child ∧ suitedTo later = mature)
    (growth : child ≠ mature) :
    ruler first = ruler later ∧ first ≠ later := ⟨one.1.trans one.2.symm, fun e => growth (teaching.1.symm.trans ((congrArg suitedTo e).trans teaching.2))⟩

/-- I-II.91.5, arg. 2. The objector invokes 1 Timothy 2:4 and the lawgiver’s aim. The identity of successive forms of direction does not follow without an injective relationship between laws and their ends. -/
theorem gods_intention_of_salvation_for_all_yields_identical_laws_only_if_one_end_allows_one_legal_means_alone
    {L E : Type}
    (oldLaw newLaw : L)
    (salvation : E)
    (endOf : L → E)
    (timothy : endOf oldLaw = salvation ∧ endOf newLaw = salvation)
    (uniqueness : ∀ a b, endOf a = endOf b → a = b) :
    oldLaw = newLaw := uniqueness oldLaw newLaw (timothy.1.trans timothy.2.symm)

/-- I-II.91.5, ad 2. Acts 4 supplies dependence of salvation upon Christ. Aquinas distinguishes preparing the people from whom he would be born and universally directing recipients after his coming. -/
theorem the_people_prepared_for_the_birth_of_christ_and_all_nations_addressed_after_his_advent_can_share_salvation_as_the_intended_end
    {S : Type}
    (earlier later : S)
    (preparesForChrist christHasCome perfectDirectionToAll : S → Prop)
    (preparation : preparesForChrist earlier ∧ ¬ christHasCome earlier)
    (fulfillment : perfectDirectionToAll later)
    (dependence : ∀ s, perfectDirectionToAll s → christHasCome s) :
    (preparesForChrist earlier ∧ ¬ perfectDirectionToAll earlier) ∧ (perfectDirectionToAll later ∧ christHasCome later) ∧ earlier ≠ later := by
  have h := fun q => preparation.2 (dependence earlier q)
  exact ⟨⟨preparation.1,h⟩,⟨fulfillment,dependence later fulfillment⟩,fun e => h (e ▸ fulfillment)⟩

/-- I-II.91.5, arg. 3. The objection reasons a fortiori from the unity of the natural rule and the greater nearness of revealed grace to the one eternal rule. It assumes uniqueness must increase in that dimension. -/
theorem the_unity_of_natural_law_transfers_to_revealed_law_only_if_nearness_to_one_source_requires_identical_particular_direction
    {N : Type}
    (natural revealed : N)
    (closer : N → N → Prop)
    (uniform : N → Prop)
    (oneNatural : uniform natural)
    (grace : closer revealed natural)
    (transfer : ∀ a b, closer a b → uniform b → uniform a) :
    uniform revealed := transfer revealed natural grace oneNatural

/-- I-II.91.5, ad 3. The two regimes can agree on what the common precepts require while a particular instruction differs. Thus agreement on the former does not entail complete agreement at every level. -/
theorem common_natural_precepts_can_be_shared_while_revealed_particulars_differ_with_the_capacity_of_the_recipients
    {Q : Type}
    (common special : Q)
    (child mature : Q → Prop)
    (agreement : child common ∧ mature common)
    (stages : child special ∧ ¬ mature special) :
    (child common ∧ mature common) ∧ common ≠ special ∧ ¬ (∀ p, child p ↔ mature p) := ⟨agreement,fun e => stages.2 (e ▸ agreement.2),fun all => stages.2 ((all special).mp stages.1)⟩

/-- I-II.91.5, s. c.. The author of Hebrews moves from priesthood changed to law changed. The Levitical priesthood and that of Christ supply the relevant distinct appointments. -/
theorem the_change_of_priesthood_in_hebrews_requires_a_corresponding_change_in_law_even_with_a_common_divine_author
    {P L : Type}
    (levitical christ : P)
    (lawOf : P → L)
    (appointments : levitical ≠ christ)
    (hebrews : ∀ a b, a ≠ b → lawOf a ≠ lawOf b) :
    lawOf levitical ≠ lawOf christ ∧ ¬ (∀ p, lawOf p = lawOf christ) := by
  have h := hebrews levitical christ appointments
  exact ⟨h,fun all => h (all levitical)⟩

/-- I-II.91.6, arg. 1. Isidore’s criterion applies to law in the proper sense. The term fomes denotes a habitual movement departing from that rational direction. -/
theorem the_fomes_fails_the_essential_criterion_for_law_if_its_proper_inclination_departs_from_reason
    {I : Type}
    (fomes : I)
    (asRule rational departs : I → Prop)
    (division : ∀ i, departs i → ¬ rational i)
    (disorder : departs fomes)
    (definition : ∀ i, asRule i → rational i) :
    ¬ asRule fomes := fun h => division fomes disorder (definition fomes h)

/-- I-II.91.6, ad 1. Aquinas assigns the legal description to the order of justice from which loss of the earlier order follows. The disposition’s own inclination gives a different description. -/
theorem the_penal_origin_of_the_fomes_can_explain_its_name_as_law_without_giving_its_disordered_inclination_directive_authority
    {I : Type}
    (fomes : I)
    (opposesReason directlyRational penalConsequence calledLawByOrigin : I → Prop)
    (disorder : opposesReason fomes)
    (origin : penalConsequence fomes)
    (norm : ∀ x, directlyRational x → ¬ opposesReason x)
    (naming : ∀ x, penalConsequence x → calledLawByOrigin x) :
    (calledLawByOrigin fomes ∧ ¬ directlyRational fomes) ∧ ¬ (∀ x, calledLawByOrigin x → directlyRational x) := by
  have distinction := Aquinas.MoralKindsOfLaw.the_fomes_has_the_name_of_law_only_under_a_penal_description opposesReason directlyRational penalConsequence fomes disorder origin norm
  have title := naming fomes distinction.1
  exact ⟨⟨title,distinction.2⟩,fun all => distinction.2 (all fomes title)⟩

/-- I-II.91.6, arg. 2. If disobedience to an inclination is not an offense, it fails the condition by which disobedience to a binding prescription counts as transgression. -/
theorem refusal_to_follow_the_fomes_cannot_count_as_transgression_on_the_same_ground_as_refusal_to_follow_a_binding_rule
    {I : Type}
    (fomes : I)
    (binding transgressesByRefusing : I → Prop)
    (law : ∀ i, binding i → transgressesByRefusing i)
    (refusal : ¬ transgressesByRefusing fomes) :
    ¬ binding fomes := fun h => refusal (law fomes h)

/-- I-II.91.6, ad 2. The reply applies the earlier distinction of measuring and measured. An effect that participates in an order can receive its name while lacking the authority whose refusal incurs transgression. -/
theorem naming_an_effect_by_participation_in_a_rule_does_not_make_refusing_the_effect_a_violation_of_that_rule
    {I : Type}
    (rule effect : I)
    (measures : I → I → Prop)
    (isStandard sharesName makesRefusalWrong : I → Prop)
    (order : measures rule effect)
    (rational : isStandard rule)
    (derivative : ∀ r i, isStandard r → measures r i → sharesName i)
    (effectOnly : ¬ isStandard effect)
    (imperative : ∀ i, makesRefusalWrong i → isStandard i) :
    (sharesName effect ∧ ¬ makesRefusalWrong effect) ∧ rule ≠ effect := by
  have participation := Aquinas.AStandardInReasonAndTheCommonEndOfAction.the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law rule effect measures isStandard sharesName order rational derivative effectOnly
  exact ⟨⟨participation.1.2,fun h => effectOnly (imperative effect h)⟩,participation.2.1⟩

/-- I-II.91.6, arg. 3. The objector treats the inclination of the fomes in itself and compares it with the established end of law. -/
theorem a_disposition_ordered_exclusively_to_private_satisfaction_fails_the_common_good_condition_of_law
    {I : Type}
    (fomes : I)
    (legal commonGood privateOnly : I → Prop)
    (ends : ∀ i, legal i → commonGood i)
    (particular : privateOnly fomes)
    (exclusive : ∀ i, privateOnly i → ¬ commonGood i) :
    ¬ legal fomes := fun h => exclusive fomes particular (ends fomes h)

/-- I-II.91.6, ad 3. Aquinas distinguishes sensitivity under reason, together with the natural animal inclination to preservation, from its departure from rational order in a human being. The name fomes attaches to the latter. -/
theorem the_ordered_sensitive_appetite_can_serve_preservation_while_disorder_in_the_same_kind_of_power_has_another_end
    {I : Type}
    (ordered disordered : I)
    (servesPreservation underReason fomes : I → Prop)
    (natural : servesPreservation ordered ∧ underReason ordered)
    (rebellion : fomes disordered)
    (definition : ∀ x, fomes x → ¬ underReason x) :
    (servesPreservation ordered ∧ ¬ fomes ordered) ∧ ordered ≠ disordered := ⟨⟨natural.1,fun h => definition ordered h natural.2⟩,fun e => definition disordered rebellion (e ▸ natural.2)⟩

/-- I-II.91.6, s. c.. Romans 7 supplies the two names and their conflict. The text therefore gives no lexical guarantee that whatever the apostle calls a law concurs with the law of the mind. -/
theorem pauls_two_named_laws_have_different_orientations_when_the_members_oppose_the_judgment_of_the_mind
    {I : Type}
    (members mind : I)
    (namedLaw : I → Prop)
    (opposes : I → I → Prop)
    (romans : namedLaw members ∧ namedLaw mind ∧ opposes members mind)
    (irreflexive : ∀ i, ¬ opposes i i) :
    members ≠ mind ∧ ¬ (∀ i, namedLaw i → ¬ opposes i mind) := ⟨fun e => irreflexive mind (e ▸ romans.2.2),fun all => all members romans.1 romans.2.2⟩

end Aquinas.RevealedDirectionTheTwoTestamentsAndTheLawOfTheMembers
