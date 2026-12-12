import Scholasticism.Aquinas.ConcordTranquilityAndCommonEndsDisputed
import Scholasticism.Aquinas.CharityAndMercy

namespace Aquinas.SufferingCompassionAndMercyDisputed

/-- II-II.30.1, arg. 1. The objector calls fault an evil yet evokes indignation at it. Restricted to the description of fault, this challenges the unqualified sufficiency claim. -/
theorem the_case_of_fault_challenges_evil_as_an_undifferentiated_sufficient_ground_for_compassion
    {E : Type}
    (evil evokesCompassion : E → Prop)
    (fault : E)
    (evilOfFault : evil fault)
    (consideredAsChosen : ¬ evokesCompassion fault) :
    ¬ (∀ e, evil e → evokesCompassion e) := fun h => consideredAsChosen (h fault evilOfFault)

/-- II-II.30.1, arg. 2. The objection cites Aristotle’s distinction between dreadful and pitiable. A more dreadful event need not move the observer to pity. -/
theorem aristotles_overwhelming_or_dreadful_case_blocks_a_uniform_law_from_amount_of_evil_to_pity
    {E : Type}
    (worse : E → E → Prop)
    (pitiable dreadful : E → Prop)
    (ordinary extreme : E)
    (comparison : worse extreme ordinary)
    (ordinaryCase : pitiable ordinary)
    (excess : dreadful extreme)
    (displacement : ∀ e, dreadful e → ¬ pitiable e) :
    ¬ (∀ x y, worse x y → pitiable y → pitiable x) := fun h => displacement extreme excess (h extreme ordinary comparison ordinaryCase)

/-- II-II.30.1, arg. 3. The objection draws on Aristotle about signs of harm. It shows that a proximate occasion of pity need not itself be an affliction. -/
theorem a_sign_that_moves_pity_can_be_distinct_from_the_affliction_it_represents
    {O : Type}
    (signOfHarm itselfHarm evokesPity : O → Prop)
    (sign : O)
    (representation : signOfHarm sign)
    (distinction : ¬ itselfHarm sign)
    (observation : ∀ s, signOfHarm s → evokesPity s) :
    ∃ s, evokesPity s ∧ ¬ itselfHarm s := ⟨sign, observation sign representation, distinction⟩

/-- II-II.30.1, s. c.. The opposing argument combines Damascene’s species classification with the general account of sorrow’s object. -/
theorem damascenes_classification_of_compassion_as_sorrow_assigns_it_an_evil_as_object
    {A E : Type}
    (compassion sorrow : A → Prop)
    (respondsTo : A → E → Prop)
    (evil : E → Prop)
    (species : ∀ a, compassion a → sorrow a)
    (objectOfSorrow : ∀ a, sorrow a → ∃ e, evil e ∧ respondsTo a e) :
    ∀ a, compassion a → ∃ e, evil e ∧ respondsTo a e := fun a h => objectOfSorrow a (species a h)

/-- II-II.30.1, ad 1. Aquinas distinguishes the fault as chosen from an attached suffering contrary to the sinner’s will. He reads Matthew 9 and Gregory on compassionate justice under the latter description. -/
theorem a_voluntary_fault_can_have_an_unwanted_consequence_that_is_an_object_of_compassion
    {E : Type}
    (voluntary unwanted pitiable : E → Prop)
    (attached : E → E → Prop)
    (fault loss : E)
    (choice : voluntary fault)
    (consequence : attached loss fault)
    (suffering : unwanted loss)
    (compassion : ∀ e, unwanted e → pitiable e) :
    voluntary fault ∧ ∃ e, attached e fault ∧ pitiable e := ⟨choice, loss, consequence, compassion loss suffering⟩

/-- II-II.30.1, ad 2. The reply compares distress over children or parents with pain over one’s own wounds to explain Aristotle’s distinction between the dreadful and the pitiable. -/
theorem when_a_close_relatives_wound_is_experienced_as_ones_own_the_grief_has_the_description_of_personal_pain
    {P E : Type}
    (asOwn personalPain : P → E → Prop)
    (suffers : P → E → Prop)
    (parent child : P)
    (loss : E)
    (caseOfChild : suffers child loss)
    (union : ∀ e, suffers child e → asOwn parent e)
    (pain : ∀ p e, asOwn p e → personalPain p e) :
    suffers child loss ∧ personalPain parent loss := ⟨caseOfChild, pain parent loss (union loss caseOfChild)⟩

/-- II-II.30.1, ad 3. The reply gives the mediation omitted by the objection. Signs represent an evil as present, just as remembered or anticipated goods can stir delight. -/
theorem a_sign_may_present_another_persons_affliction_to_the_mind_and_thus_occasion_pity
    {S E : Type}
    (represents : S → E → Prop)
    (pitiable : E → Prop)
    (evokesPity : S → Prop)
    (sign : S)
    (loss : E)
    (representation : represents sign loss)
    (suffering : pitiable loss)
    (presentation : ∀ s e, represents s e → pitiable e → evokesPity s) :
    ∃ e, represents sign e ∧ pitiable e ∧ evokesPity sign := ⟨loss, representation, suffering, presentation sign loss representation suffering⟩

/-- II-II.30.2, arg. 1. God’s mercy and the denial of defect in God supply the objection against a necessity asserted without distinguishing the mode of mercy. -/
theorem the_psalms_attribution_of_mercy_to_god_challenges_defect_as_an_unqualified_necessary_condition
    {P : Type}
    (merciful hasDefect : P → Prop)
    (god : P)
    (psalm : merciful god)
    (perfection : ¬ hasDefect god) :
    ¬ (∀ p, merciful p → hasDefect p) := fun h => perfection (h god psalm)

/-- II-II.30.2, arg. 2. The objection invokes those whose condition is already desperate, and compares their response with someone still able to attend to another’s need. -/
theorem aristotles_case_of_a_person_overwhelmed_by_loss_disproves_an_unrestricted_rule_from_greater_need_to_greater_pity
    {P : Type}
    (worseOff : P → P → Prop)
    (pities : P → Prop)
    (distressed other : P)
    (condition : worseOff distressed other)
    (capitulation : ¬ pities distressed)
    (comparison : pities other) :
    ¬ (∀ x y, worseOff x y → pities y → pities x) := fun h => capitulation (h distressed other condition comparison)

/-- II-II.30.2, arg. 3. The objection takes a received insult as a species of defect and cites Aristotle on the disposition in which compassion fails. -/
theorem the_disposition_following_an_insult_can_coexist_with_a_defect_and_absence_of_compassion
    {P : Type}
    (sufferedInsult suffersDefect merciful : P → Prop)
    (person : P)
    (insult : sufferedInsult person)
    (injury : ∀ p, sufferedInsult p → suffersDefect p)
    (disposition : ¬ merciful person) :
    ∃ p, suffersDefect p ∧ ¬ merciful p := ⟨person, injury person insult, disposition⟩

/-- II-II.30.2, s. c.. The opposing argument locates a perceived lack behind sorrow and carries this analysis to human compassion. -/
theorem the_defect_relevant_to_sorrow_applies_to_compassion_through_its_classification_as_a_sorrow
    {A : Type}
    (compassion sorrow perceivedLack : A → Prop)
    (species : ∀ a, compassion a → sorrow a)
    (lack : ∀ a, sorrow a → perceivedLack a) :
    ∀ a, compassion a → perceivedLack a := fun a h => lack a (species a h)

/-- II-II.30.2, ad 1. Aquinas grounds divine mercy in love for creatures as belonging to God. This supplies the union route independently of the human vulnerability route. -/
theorem divine_mercy_in_the_reply_is_explained_by_love_for_creatures_without_predicating_a_defect_in_god
    {P : Type}
    (lovesAsOwn showsMercyTo : P → P → Prop)
    (hasDefect : P → Prop)
    (god creature : P)
    (love : lovesAsOwn god creature)
    (mercy : ∀ p q, lovesAsOwn p q → showsMercyTo p q)
    (perfection : ¬ hasDefect god) :
    showsMercyTo god creature ∧ ¬ hasDefect god := ⟨mercy god creature love, perfection⟩

/-- II-II.30.2, ad 2. Aquinas gives two limits on the vulnerability route. The formalized argument is the second, where fear monopolizes attention. -/
theorem absorption_in_ones_own_fear_can_interrupt_attention_to_anothers_distress
    {P : Type}
    (absorbedByFear attendsToOther feelsPity : P → Prop)
    (sufferer : P)
    (fear : absorbedByFear sufferer)
    (distraction : ∀ p, absorbedByFear p → ¬ attendsToOther p)
    (attention : ∀ p, feelsPity p → attendsToOther p) :
    ¬ feelsPity sufferer := fun h => distraction sufferer fear (attention sufferer h)

/-- II-II.30.2, ad 3. Alongside his account of anger Aquinas uses Gregory’s distinction between compassion and disdain. The proof isolates the role of judging every affliction deserved. -/
theorem a_proud_estimate_of_the_afflicted_as_deserving_can_block_compassion_under_the_desert_appraisal
    {P E : Type}
    (deemsDeserved pitiesAsUndeserved : P → E → Prop)
    (proud : P)
    (suffering : E)
    (estimate : deemsDeserved proud suffering)
    (appraisal : ∀ p e, pitiesAsUndeserved p e → ¬ deemsDeserved p e) :
    ¬ pitiesAsUndeserved proud suffering := fun h => appraisal proud suffering h estimate

/-- II-II.30.3, arg. 1. The objection joins Sallust on an impediment to counsel with Aristotle on virtue and deliberated choice. -/
theorem sallusts_account_of_compassion_disrupting_deliberation_excludes_it_only_under_that_description
    {A : Type}
    (disruptsCounsel allowsRightChoice virtuous : A → Prop)
    (response : A)
    (sallust : disruptsCounsel response)
    (obstruction : ∀ a, disruptsCounsel a → ¬ allowsRightChoice a)
    (virtue : ∀ a, virtuous a → allowsRightChoice a) :
    ¬ virtuous response := fun h => obstruction response sallust (virtue response h)

/-- II-II.30.3, arg. 2. The objector takes Aristotle’s indignation to be praiseworthy and contrary to mercy and uses this to challenge mercy’s status. -/
theorem the_nemesis_objection_depends_on_an_incompatibility_between_praiseworthy_passions_and_opposition_to_virtue
    {A : Type}
    (praised virtue : A → Prop)
    (opposite : A → A → Prop)
    (indignation mercy : A)
    (aristotle : praised indignation)
    (opposition : opposite indignation mercy)
    (incompatibility : ∀ x y, praised x → opposite x y → ¬ virtue y) :
    ¬ virtue mercy := incompatibility indignation mercy aristotle opposition

/-- II-II.30.3, arg. 3. The objection transfers the previous results about joy and peace to weeping with those who weep, without yet asking whether misery gives mercy a distinct object. -/
theorem the_analogy_with_joy_and_peace_needs_every_effect_of_charity_to_lack_a_distinct_formal_object
    {A : Type}
    (followsCharity hasSpecialObject distinctVirtue : A → Prop)
    (mercy : A)
    (effect : followsCharity mercy)
    (uniformity : ∀ a, followsCharity a → ¬ hasSpecialObject a)
    (specification : ∀ a, distinctVirtue a → hasSpecialObject a) :
    ¬ distinctVirtue mercy := fun h => uniformity mercy effect (specification mercy h)

/-- II-II.30.3, arg. 4. The objection rehearses the divisions of virtues and the Aristotelian means. Its elimination depends in particular on the moral-virtue exclusion later disputed. -/
theorem eliminating_every_division_of_virtue_excludes_mercy_only_if_its_placement_among_moral_virtues_is_also_excluded
    {H : Type}
    (virtue theological moral intellectual : H → Prop)
    (mercy : H)
    (division : ∀ h, virtue h → theological h ∨ moral h ∨ intellectual h)
    (claims : ¬ theological mercy ∧ ¬ moral mercy ∧ ¬ intellectual mercy) :
    ¬ virtue mercy := Aquinas.JoyParticipationAndRestDisputed.exclusion_from_each_kind_excludes_a_separate_virtue_under_the_received_classification virtue theological moral intellectual mercy division claims

/-- II-II.30.3, s. c.. Augustine commends Cicero’s praise of Caesar. The proof reconstructs the classificatory force of “among your virtues”. -/
theorem augustines_approval_of_ciceros_praise_treats_mercy_as_among_caesars_virtues
    {H : Type}
    (praisedAmongVirtues virtue : H → Prop)
    (mercy : H)
    (cicero : praisedAmongVirtues mercy)
    (reading : ∀ h, praisedAmongVirtues h → virtue h) :
    virtue mercy := reading mercy cicero

/-- II-II.30.3, ad 1. Aquinas restricts Sallust’s case to the passion uncontrolled by reason. Augustine’s conditions for relief in the body supply a counter-instance to extending this rebuke to every merciful act. -/
theorem the_rebuke_of_unregulated_pity_leaves_open_reason_governed_relief_preserving_justice
    {A : Type}
    (relievesNeed preservesJustice regulated virtuous : A → Prop)
    (act : A)
    (assistance : relievesNeed act)
    (just : preservesJustice act)
    (reason : ∀ a, relievesNeed a → preservesJustice a → regulated a)
    (virtue : ∀ a, regulated a → virtuous a) :
    ∃ a, relievesNeed a ∧ virtuous a := ⟨act, assistance, Aquinas.CharityAndMercy.merciful_relief_can_be_governed_by_reason_and_preserve_justice relievesNeed preservesJustice regulated virtuous act assistance just reason virtue⟩

/-- II-II.30.3, ad 2. Aquinas distinguishes sorrow at harm judged undeserved from indignation at an unmerited advantage. The distinction allows the same moral disposition to explain the two responses. -/
theorem indignation_and_pity_can_be_explained_by_different_judgments_about_what_a_sufferer_deserves
    {E : Type}
    (undeservedHarm unmeritedAdvantage pities resentsInjustice : E → Prop)
    (loss gain : E)
    (misfortune : undeservedHarm loss)
    (advantage : unmeritedAdvantage gain)
    (compassion : ∀ e, undeservedHarm e → pities e)
    (indignation : ∀ e, unmeritedAdvantage e → resentsInjustice e) :
    pities loss ∧ resentsInjustice gain := ⟨compassion loss misfortune, indignation gain advantage⟩

/-- II-II.30.3, ad 3. The reply qualifies the analogy. Misery as such gives mercy a distinct formal object even if charity moves one to act. -/
theorem another_persons_misery_supplies_a_further_object_description_absent_in_the_cases_of_joy_and_peace
    {A : Type}
    (followsCharity addsMiseryAsObject : A → Prop)
    (mercy joy : A)
    (effect : followsCharity mercy)
    (specification : addsMiseryAsObject mercy)
    (earlierCase : followsCharity joy ∧ ¬ addsMiseryAsObject joy) :
    (∃ a, followsCharity a ∧ addsMiseryAsObject a) ∧ (∃ a, followsCharity a ∧ ¬ addsMiseryAsObject a) := ⟨⟨mercy, effect, specification⟩, joy, earlierCase⟩

/-- II-II.30.3, ad 4. Aquinas notes that Aristotle can classify the response as a passion. He asks whether its exercise proceeds from a stable elective habit. -/
theorem a_praiseworthy_passion_can_issue_from_a_habit_of_choice_and_then_qualify_as_a_virtues_act
    {A : Type}
    (passion fromElectiveHabit virtuousExercise : A → Prop)
    (mercy : A)
    (movement : passion mercy)
    (habit : fromElectiveHabit mercy)
    (selection : ∀ a, passion a → fromElectiveHabit a → virtuousExercise a) :
    passion mercy ∧ virtuousExercise mercy := ⟨movement, selection mercy movement habit⟩

/-- II-II.30.4, arg. 1. Hosea 6 and Matthew 12 give a comparison with sacrifice. To generalize the objector must add the preeminence of worship and a rule for composing priorities. -/
theorem preference_to_sacrifice_does_not_alone_rank_mercy_above_every_virtue
    {V : Type}
    (prior atLeast : V → V → Prop)
    (mercy cult : V)
    (hosea : prior mercy cult)
    (estimate : ∀ v, v ≠ mercy → atLeast cult v)
    (composition : ∀ x y z, prior x y → atLeast y z → prior x z) :
    ∀ v, v ≠ mercy → prior mercy v := fun v h => composition mercy cult v hosea (estimate v h)

/-- II-II.30.4, arg. 2. The objection takes mercy and piety as the sum of Christian discipline and extends the scope to every virtue. -/
theorem the_gloss_on_first_timothy_yields_a_universal_ranking_under_an_unrestricted_scope_for_christian_discipline
    {V : Type}
    (virtue withinDiscipline : V → Prop)
    (rankedUnderMercy : V → Prop)
    (discipline : ∀ v, virtue v → withinDiscipline v)
    (glossReading : ∀ v, withinDiscipline v → rankedUnderMercy v) :
    ∀ v, virtue v → rankedUnderMercy v := fun v h => glossReading v (discipline v h)

/-- II-II.30.4, arg. 3. The Psalm and Luke 6 give mercy as an imitation of the Father. The objection ranks virtues by the likeness it ascribes to this act. -/
theorem the_objection_from_imitating_divine_mercy_needs_likeness_in_act_to_determine_the_entire_ranking
    {V : Type}
    (mostLikeDivineAction greatest : V → Prop)
    (mercy : V)
    (scripturalReading : mostLikeDivineAction mercy)
    (measure : ∀ v, mostLikeDivineAction v → greatest v) :
    greatest mercy := measure mercy scripturalReading

/-- II-II.30.4, s. c.. The opposing authority reads the concluding “above all” after the instruction to put on mercy. -/
theorem pauls_order_in_colossians_places_charity_above_the_mercy_he_has_already_named
    {V : Type}
    (named : V → Prop)
    (prior : V → V → Prop)
    (charity mercy : V)
    (list : named mercy)
    (distinction : mercy ≠ charity)
    (colossians : ∀ v, named v → v ≠ charity → prior charity v) :
    prior charity mercy := colossians mercy list distinction

/-- II-II.30.4, ad 1. The reply interprets the prophetic comparison through the end of offerings. God has no need of them, and Hebrews commends beneficence and sharing. -/
theorem a_form_of_service_more_directly_helping_the_neighbor_can_be_preferred_as_a_sacrifice
    {A : Type}
    (moreDirectlyHelps preferredAsOffering : A → A → Prop)
    (mercy sacrifice : A)
    (utility : moreDirectlyHelps mercy sacrifice)
    (endOfOffering : ∀ a b, moreDirectlyHelps a b → preferredAsOffering a b) :
    preferredAsOffering mercy sacrifice := endOfOffering mercy sacrifice utility

/-- II-II.30.4, ad 2. The reply restricts the Gloss’s summary to external works and gives charity a higher place for the human person’s union with God. -/
theorem the_priority_of_mercy_among_outward_works_is_consistent_with_a_higher_interior_union
    {V : Type}
    (suppliesDefect lesserService : V → Prop)
    (priorInRelief higherForHuman : V → V → Prop)
    (mercy charity service : V)
    (remedy : suppliesDefect mercy)
    (comparison : lesserService service)
    (outward : ∀ x y, suppliesDefect x → lesserService y → priorInRelief x y)
    (interior : higherForHuman charity mercy) :
    priorInRelief mercy service ∧ higherForHuman charity mercy := Aquinas.CharityAndMercy.the_relation_to_god_and_relief_of_a_neighbor_have_different_priority_scales suppliesDefect lesserService priorInRelief higherForHuman mercy charity service remedy comparison outward interior

/-- II-II.30.4, ad 3. The reply distinguishes likeness by union through charity from likeness in the merciful work one performs and gives the former priority for the agent. -/
theorem affective_union_and_resemblance_of_action_supply_two_distinct_accounts_of_likeness_to_god
    {V : Type}
    (unites resemblesInWork : V → Prop)
    (higher : V → V → Prop)
    (charity mercy : V)
    (love : unites charity)
    (image : resemblesInWork mercy)
    (humanComparison : ∀ x y, unites x → resemblesInWork y → higher x y) :
    higher charity mercy := humanComparison charity mercy love image

end Aquinas.SufferingCompassionAndMercyDisputed
