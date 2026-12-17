import Scholasticism.Aquinas.CharityAndItsObjects
import Scholasticism.Aquinas.TheNumberingOfTheTenWordsAndTheImagesOfTheSanctuary

namespace Aquinas.TheContentAndOrderOfObligationsInTheTwoTables

/-- I-II.100.5, arg. 1. The objection cites Ambrose on transgression, then counts faults against God, neighbor and self. It challenges an exhaustive catalogue when an exclusively self-regarding duty is absent. -/
theorem the_three_objects_of_fault_expose_an_omission_only_if_every_fault_requires_an_explicit_command_in_the_elementary_list
    {F : Type}
    (selfFault : F)
    (disordered expresslyExcluded : F → Prop)
    (fault : disordered selfFault)
    (omission : ¬ expresslyExcluded selfFault) :
    ¬ (∀ f, disordered f → expresslyExcluded f) := fun all => omission (all selfFault fault)

/-- I-II.100.5, ad 1. Deuteronomy 10 supplies the distinction between the immediately heard words and instruction mediated by the wise. The proof tests the inference that a self-regarding obligation taught later is therefore no duty. -/
theorem immediate_recognition_of_interpersonal_debt_and_the_teaching_needed_for_self_regarding_debt_explain_different_places_in_the_law
    {A : Type}
    (neighbor inward : A)
    (owed recognizedImmediately inTen instructed : A → Prop)
    (debts : owed neighbor ∧ owed inward)
    (publicDebt : recognizedImmediately neighbor)
    (inwardDebt : instructed inward ∧ ¬ recognizedImmediately inward)
    (immediate : ∀ a, inTen a → recognizedImmediately a) :
    (owed inward ∧ instructed inward ∧ ¬ inTen inward) ∧ neighbor ≠ inward ∧ ¬ (∀ a, owed a → inTen a) := by
  have outside := fun h => inwardDebt.2 (immediate inward h)
  exact ⟨⟨debts.2,inwardDebt.1,outside⟩,fun e => inwardDebt.2 (e ▸ publicDebt),fun all => outside (all inward debts.2)⟩

/-- I-II.100.5, arg. 2. The objector extends the written place of the Sabbath to sacrifices and other solemnities by their shared relation to worship. -/
theorem placing_every_rite_of_worship_in_the_ten_words_requires_a_generalization_from_the_sabbath_to_the_other_solemnities
    {P : Type}
    (sabbath sacrifice : P)
    (forWorship inTen : P → Prop)
    (sabbathCase : forWorship sabbath ∧ inTen sabbath)
    (otherCase : forWorship sacrifice)
    (parity : ∀ p q, forWorship p → inTen p → forWorship q → inTen q) :
    inTen sacrifice := parity sabbath sacrifice sabbathCase.1 sabbathCase.2 otherCase

/-- I-II.100.5, ad 2. The reply reads Exodus 20 through creation, Isaiah 58 through spiritual rest and Passover through deliverance and the Passion. It distinguishes an event ordered to the end from the end it leads to. -/
theorem the_passover_can_figure_an_event_leading_to_the_rest_which_the_sabbath_figures_as_an_end
    {R G : Type}
    (sabbath passover : R)
    (creation rest deliverance passion : G)
    (remembers prefigures : R → G → Prop)
    (leadsTo : G → G → Prop)
    (sabbathWitness : remembers sabbath creation ∧ prefigures sabbath rest)
    (pasch : remembers passover deliverance ∧ prefigures passover passion)
    (christ : leadsTo passion rest)
    (temporal : passion ≠ rest) :
    (∃ g, prefigures passover g ∧ leadsTo g rest ∧ g ≠ rest) ∧ (prefigures sabbath rest ∧ remembers sabbath creation ∧ remembers passover deliverance) := ⟨⟨passion,pasch.2,christ,temporal⟩,sabbathWitness.2,sabbathWitness.1,pasch.1⟩

/-- I-II.100.5, arg. 3. The objector likens perjury, blasphemy and false teaching as wrongs against God, then assumes parity of explicit treatment. -/
theorem common_opposition_to_god_would_require_an_express_separate_prohibition_for_false_teaching_if_it_did_so_for_every_such_offense
    {F : Type}
    (perjury blasphemy falseTeaching : F)
    (againstGod explicitRule : F → Prop)
    (offenses : againstGod perjury ∧ againstGod blasphemy ∧ againstGod falseTeaching)
    (oathRule : explicitRule perjury)
    (likeness : ∀ x y, againstGod x → explicitRule x → againstGod y → explicitRule y) :
    explicitRule blasphemy ∧ explicitRule falseTeaching := ⟨likeness perjury blasphemy offenses.1 oathRule offenses.2.1,likeness perjury falseTeaching offenses.1 oathRule offenses.2.2⟩

/-- I-II.100.5, ad 3. Hebrews 6:16 grounds the widespread use of oaths in confirming disputed claims. The gloss on taking the Name in vain extends it to saying Christ is a creature. The shared prohibition permits a further interpretation even though the two faults have different prevalence. -/
theorem a_command_addressing_the_common_use_of_oaths_can_also_be_read_as_excluding_the_specific_error_about_the_son
    {F : Type}
    (perjury callsChristCreated : F)
    (commonFault withinCommand : F → Prop)
    (frequency : commonFault perjury ∧ ¬ commonFault callsChristCreated)
    (oath : withinCommand perjury)
    (gloss : withinCommand callsChristCreated) :
    (withinCommand perjury ∧ withinCommand callsChristCreated) ∧ perjury ≠ callsChristCreated ∧ ¬ (∀ f, withinCommand f → commonFault f) := ⟨⟨oath,gloss⟩,fun e => frequency.2 (e ▸ frequency.1),fun all => frequency.2 (all callsChristCreated gloss)⟩

/-- I-II.100.5, arg. 4. The objector reads the end of the command in 1 Timothy 1:5 together with natural affection for children. A further assumption transfers the explicit filial precept to every object of charity. -/
theorem the_extension_of_charity_to_all_neighbors_yields_an_express_positive_command_to_each_only_if_the_end_exhausts_the_form_of_the_law
    {P : Type}
    (parent child : P)
    (loved positiveRule : P → Prop)
    (family : loved parent ∧ loved child)
    (honor : positiveRule parent)
    (transfer : ∀ x y, loved x → positiveRule x → loved y → positiveRule y) :
    positiveRule child := transfer parent child family.1 honor family.2

/-- I-II.100.5, ad 4. The prohibition of injury covers everyone. The duty to return an identifiable benefit singles out the parent who gave being and education. The absence of this particular debt in the reverse direction leaves the distinct duties of parents untouched. -/
theorem the_origins_of_life_and_upbringing_explain_an_antecedent_filial_debt_which_is_not_required_for_the_universal_prohibition_of_injury
    {P : Type}
    (parent child : P)
    (givesOrigin nurtures owesReturn mustAvoidInjuring : P → P → Prop)
    (origin : givesOrigin parent child)
    (upbringing : nurtures parent child)
    (gratitude : ∀ x y, givesOrigin x y → nurtures x y → owesReturn y x)
    (reverse : ¬ owesReturn parent child)
    (noHarm : ∀ x y, mustAvoidInjuring x y) :
    (owesReturn child parent ∧ ¬ owesReturn parent child) ∧ (mustAvoidInjuring parent child ∧ mustAvoidInjuring child parent) ∧ ¬ (∀ x y, mustAvoidInjuring x y → owesReturn x y) := ⟨⟨gratitude parent child origin upbringing,reverse⟩,⟨noHarm parent child,noHarm child parent⟩,fun all => reverse (all parent child (noHarm parent child))⟩

/-- I-II.100.5, arg. 5. The objection reasons from theft and adultery to the inward and outward aspects of other wrongs. Common capacity for inward sin supplies its proposed equal treatment. -/
theorem extending_the_separate_mention_of_desire_from_theft_to_false_witness_requires_equal_treatment_of_every_inward_and_outward_pair
    {F : Type}
    (theft witness : F)
    (inwardPossible outwardNamed desireNamed : F → Prop)
    (double : inwardPossible theft ∧ outwardNamed theft ∧ desireNamed theft)
    (parallelCase : inwardPossible witness ∧ outwardNamed witness)
    (parity : ∀ a b, inwardPossible a → outwardNamed a → desireNamed a → inwardPossible b → outwardNamed b → desireNamed b) :
    desireNamed witness := parity theft witness double.1 double.2.1 double.2.2 parallelCase.1 parallelCase.2

/-- I-II.100.5, ad 5. Aquinas contrasts useful wealth and pleasurable satisfaction with falsehood or harm desired for something else. The existence of a desire for an ulterior end does not make the evil under its own description naturally attractive. -/
theorem a_good_under_the_aspect_of_use_or_pleasure_and_an_evil_desired_for_some_further_end_call_for_different_treatment_of_desire
    {O : Type}
    (wealth falsehood : O)
    (desiredUnderOwnAspect desiredForAnother desired : O → Prop)
    (useful : desiredUnderOwnAspect wealth)
    (aversion : ¬ desiredUnderOwnAspect falsehood)
    (ulterior : desiredForAnother falsehood)
    (movement : ∀ x, desiredForAnother x → desired x) :
    (desired falsehood ∧ ¬ desiredUnderOwnAspect falsehood) ∧ wealth ≠ falsehood ∧ ¬ (∀ x, desired x → desiredUnderOwnAspect x) := by
  have h := movement falsehood ulterior
  exact ⟨⟨h,aversion⟩,fun e => aversion (e ▸ useful),fun all => aversion (all falsehood h)⟩

/-- I-II.100.5, arg. 6. The objection reasons from the susceptibility of both appetites to disorder to equal explicit mention of both. -/
theorem the_two_appetites_can_both_give_occasion_for_fault_while_the_analogy_to_an_express_prohibition_needs_an_additional_premise
    {F : Type}
    (desire anger : F)
    (disorderedPossible named : F → Prop)
    (powers : disorderedPossible desire ∧ disorderedPossible anger)
    (firstCase : named desire)
    (transfer : ∀ x y, disorderedPossible x → named x → disorderedPossible y → named y) :
    named anger := transfer desire anger powers.1 firstCase powers.2

/-- I-II.100.5, ad 6. The reply presupposes the derivation of irascible movements from concupiscible ones. The elementary precepts can address a root on which a later movement depends, leaving that movement implicit in the list. -/
theorem the_elementary_treatment_of_desire_can_address_the_root_of_a_derivative_passion_without_listing_that_passion_separately
    {P : Type}
    (rootPassion derivative : P)
    (proceedsFrom : P → P → Prop)
    (namedElementary : P → Prop)
    (derivation : proceedsFrom derivative rootPassion)
    (teaching : namedElementary rootPassion)
    (economy : ∀ p r, proceedsFrom p r → namedElementary r → ¬ namedElementary p) :
    (∃ r, proceedsFrom derivative r ∧ namedElementary r) ∧ ¬ namedElementary derivative ∧ derivative ≠ rootPassion := by
  have h := economy derivative rootPassion derivation teaching
  exact ⟨⟨rootPassion,derivation,teaching⟩,h,fun e => h (e.symm ▸ teaching)⟩

/-- I-II.100.5, s. c.. Deuteronomy 4:13 joins disclosure, enjoined observance and inscription. These are three relations of the same covenant words. A written datum supplies a practical obligation here through the separate statement that compliance was commanded. -/
theorem deuteronomy_relates_the_covenant_words_to_the_two_written_tables_and_the_obligation_to_act
    {W : Type}
    (covenantWord inscribed disclosed commanded mustKeep : W → Prop)
    (word : W)
    (covenant : covenantWord word)
    (tablets : ∀ w, covenantWord w → inscribed w ∧ disclosed w)
    (precept : ∀ w, covenantWord w → commanded w)
    (duty : ∀ w, commanded w → mustKeep w) :
    ∃ w, inscribed w ∧ disclosed w ∧ mustKeep w := ⟨word,(tablets word covenant).1,(tablets word covenant).2,duty word (precept word covenant)⟩

/-- I-II.100.5, co.. A community requires right relations to its head and to its fellows. Aquinas divides the latter between returning an identifiable debt and avoiding harm to anyone. The proof combines these two demands without construing a special debt to every fellow member. -/
theorem the_two_relations_constituting_a_community_under_god_explain_why_personal_debts_and_the_prohibition_of_harm_both_belong_to_the_second_table
    {P : Type}
    (member parent stranger : P)
    (fellow owes returnsBenefit avoidsHarm : P → P → Prop)
    (rightlyOrdered : P → Prop)
    (order : rightlyOrdered member)
    (fellows : fellow member parent ∧ fellow member stranger)
    (debts : owes member parent ∧ ¬ owes member stranger)
    (justice : ∀ x y, rightlyOrdered x → fellow x y → owes x y → returnsBenefit x y)
    (commonDuty : ∀ x y, rightlyOrdered x → fellow x y → avoidsHarm x y) :
    (returnsBenefit member parent ∧ avoidsHarm member parent) ∧ (avoidsHarm member stranger ∧ ¬ owes member stranger) ∧ ¬ (∀ y, avoidsHarm member y → owes member y) := ⟨⟨justice member parent order fellows.1 debts.1,commonDuty member parent order fellows.1⟩,⟨commonDuty member stranger order fellows.2,debts.2⟩,fun all => debts.2 (all stranger (commonDuty member stranger order fellows.2))⟩

/-- I-II.100.6, arg. 1. The objection reads 1 John 4:20 through the greater sensory familiarity of the neighbor. To infer a reversal of the two tables it must give sensory priority control of the ordering. -/
theorem the_visible_brother_comes_first_in_the_list_only_if_the_order_of_familiarity_determines_the_order_of_the_commandments
    {P : Type}
    (brother god : P)
    (betterKnown prior : P → P → Prop)
    (john : betterKnown brother god)
    (inference : ∀ x y, betterKnown x y → prior x y)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x) :
    prior brother god ∧ ¬ prior god brother := by
  have h := inference brother god john
  exact ⟨h,asymmetry brother god h⟩

/-- I-II.100.6, ad 1. Aquinas accepts the objector’s point about sense, then invokes the formal ground of charity to explain the first table. The earlier formal result about the kind of love is applied together with sensory difference. -/
theorem the_visible_neighbors_sensory_priority_can_coexist_with_the_divine_ground_of_both_acts_of_charity
    {A R K : Type}
    (divineLove neighborLove : A)
    (ground : A → R)
    (kind : A → K)
    (seenObject : A → Prop)
    (sensory : seenObject neighborLove ∧ ¬ seenObject divineLove)
    (divineReason : ground neighborLove = ground divineLove)
    (species : ∀ a b, ground a = ground b → kind a = kind b) :
    (kind neighborLove = kind divineLove ∧ neighborLove ≠ divineLove) ∧ ¬ (∀ a b, kind a = kind b → seenObject a → seenObject b) := by
  have same := Aquinas.CharityAndItsObjects.love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god ground kind divineLove neighborLove divineReason species
  exact ⟨⟨same,fun e => sensory.2 (e ▸ sensory.1)⟩,fun all => sensory.2 (all neighborLove divineLove same sensory.1)⟩

/-- I-II.100.6, arg. 2. The objection cites Boethius for a practical sequence and transfers it to textual order. -/
theorem the_practical_priority_of_removing_vice_over_planting_virtue_yields_a_negative_command_first_only_by_transfer_to_the_order_of_instructions
    {A : Type}
    (removeVice cultivateVirtue : A)
    (inPractice inInstruction : A → A → Prop)
    (boethius : inPractice removeVice cultivateVirtue)
    (transfer : ∀ x y, inPractice x y → inInstruction x y)
    (directed : ∀ x y, inInstruction x y → ¬ inInstruction y x) :
    inInstruction removeVice cultivateVirtue ∧ ¬ inInstruction cultivateVirtue removeVice := by
  have h := transfer removeVice cultivateVirtue boethius
  exact ⟨h,directed removeVice cultivateVirtue h⟩

/-- I-II.100.6, ad 2. Psalm 33:15 and Isaiah 1:16–17 support ceasing wrong before doing good in execution. A straight standard discloses the crooked in judgment, and Romans 3:20 makes law a source of knowledge of sin. Neither sequence yields a universal priority of all negative over all affirmative precepts. -/
theorem the_order_of_reform_and_the_order_of_discerning_a_fault_from_a_standard_can_run_in_opposite_directions
    {A : Type}
    (right crooked : A)
    (firstInReform firstInKnowledge : A → A → Prop)
    (practice : firstInReform crooked right)
    (measure : firstInKnowledge right crooked)
    (asymmetric : ∀ x y, firstInKnowledge x y → ¬ firstInKnowledge y x) :
    (firstInReform crooked right ∧ ¬ firstInKnowledge crooked right) ∧ ¬ (∀ x y, firstInReform x y → firstInKnowledge x y) := by
  have h := asymmetric right crooked measure
  exact ⟨⟨practice,h⟩,fun all => h (all crooked right practice)⟩

/-- I-II.100.6, arg. 3. The objector reasons from what initiates speech or deed to where its prohibition belongs in the text. -/
theorem the_priority_of_inward_movement_in_execution_would_put_coveting_first_if_pedagogy_followed_the_order_of_performance
    {A : Type}
    (heart speech deed : A)
    (inExecution inTeaching : A → A → Prop)
    (causal : inExecution heart speech ∧ inExecution heart deed)
    (transfer : ∀ x y, inExecution x y → inTeaching x y) :
    inTeaching heart speech ∧ inTeaching heart deed := ⟨transfer heart speech causal.1,transfer heart deed causal.2⟩

/-- I-II.100.6, ad 3. The reply distinguishes temporal or executive priority from the order in which reason recognizes a prohibition. -/
theorem an_inward_fault_can_initiate_an_outward_act_while_its_prohibition_is_recognized_only_after_the_outward_prohibition
    {A : Type}
    (desire deed : A)
    (causesEarlier recognizedEarlier : A → A → Prop)
    (action : causesEarlier desire deed)
    (teaching : recognizedEarlier deed desire)
    (orderRule : ∀ x y, recognizedEarlier x y → ¬ recognizedEarlier y x) :
    (causesEarlier desire deed ∧ ¬ recognizedEarlier desire deed) ∧ ¬ (∀ x y, causesEarlier x y → recognizedEarlier x y) := by
  have h := orderRule deed desire teaching
  exact ⟨⟨action,h⟩,fun all => h (all desire deed action)⟩

/-- I-II.100.6, s. c.. The proof uses the interpretive generalization of Romans 13:1 in the counterauthority together with the immediate divine communication accepted earlier. Paul’s immediate subject is authority. -/
theorem the_appeal_to_romans_applies_a_principle_of_divine_order_to_precepts_taken_to_have_been_given_immediately
    {P : Type}
    (word : P)
    (immediate fromGod ordered : P → Prop)
    (tablets : immediate word)
    (origin : ∀ p, immediate p → fromGod p)
    (paulineReading : ∀ p, fromGod p → ordered p) :
    fromGod word ∧ ordered word := ⟨origin word tablets,paulineReading word (origin word tablets)⟩

/-- I-II.100.6, co.. Aquinas begins from God as the end of a shared life, then places the persons from whom life was received first among neighbors. The priority derived from benefaction composes with that of the end. -/
theorem priority_of_the_common_end_and_the_special_debt_to_parents_generate_a_sequence_within_and_across_the_two_tables
    {R : Type}
    (divine parents other : R)
    (greaterBenefit greaterDebt earlier : R → R → Prop)
    (endFirst : earlier divine parents)
    (origin : greaterBenefit parents other)
    (gratitude : ∀ x y, greaterBenefit x y → greaterDebt x y)
    (arrangement : ∀ x y, greaterDebt x y → earlier x y)
    (trans : ∀ x y z, earlier x y → earlier y z → earlier x z) :
    earlier parents other ∧ earlier divine other := by
  have near := Aquinas.MoralDecalogue.priority_of_benefaction_explains_the_place_of_parents greaterBenefit greaterDebt earlier parents other origin gratitude arrangement
  exact ⟨near,trans divine parents other endFirst near⟩

end Aquinas.TheContentAndOrderOfObligationsInTheTwoTables
