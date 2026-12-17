import Scholasticism.Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed

namespace Aquinas.ReligiousHonorAndTheUseOfVisibleSignsDisputed

/-- II-II.89.4, arg. 1. The objection citing Hebrews 6 infers from the human dispute to the character of the oath. Its premise would have to exclude every religious act concerning human affairs. -/
theorem the_human_subject_of_a_dispute_excludes_a_religious_act_only_if_its_subject_alone_fixes_its_character
    {A : Type}
    (concernsHumanDispute religiousAct : A → Prop)
    (oath : A)
    (hebrews : concernsHumanDispute oath)
    (assumption : ∀ a, concernsHumanDispute a → ¬ religiousAct a) :
    ¬ religiousAct oath := assumption oath hebrews

/-- II-II.89.4, arg. 2. The objection invokes Cicero on offering worship. An appeal can offer honor without transferring a possession, a distinction on which the reply turns. -/
theorem the_absence_of_a_material_oblation_does_not_settle_whether_the_speaker_offers_reverence
    {A : Type}
    (transfersProperty offersHonor : A → Prop)
    (appeal : A)
    (noProperty : ¬ transfersProperty appeal)
    (honor : offersHonor appeal) :
    ¬ (∀ a, offersHonor a → transfersProperty a) := fun h => noProperty (h appeal honor)

/-- II-II.89.4, arg. 3. The objector assigns the oath the end of establishing a human claim. It can exclude worship only under a further rule ruling out reverence whenever that end is intended. -/
theorem the_objection_from_confirmation_as_an_end_needs_an_exclusion_of_any_simultaneous_expression_of_reverence
    {A : Type}
    (confirmsClaim exhibitsReverence actOfReligion : A → Prop)
    (oath : A)
    (aim : confirmsClaim oath)
    (exclusion : ∀ a, confirmsClaim a → ¬ exhibitsReverence a)
    (religion : ∀ a, actOfReligion a → exhibitsReverence a) :
    ¬ actOfReligion oath := fun h => exclusion oath aim (religion oath h)

/-- II-II.89.4, s. c.. Aquinas reads the linked imperatives in Deuteronomy 6 under divine service. His classification depends on treating the invocation as an instance of the service named there. -/
theorem the_contrary_reads_swearing_in_deuteronomy_under_the_service_due_to_god
    {A : Type}
    (underDivineService belongsToWorship : A → Prop)
    (namedOath : A)
    (deuteronomy : underDivineService namedOath)
    (exegesis : ∀ a, underDivineService a → belongsToWorship a) :
    belongsToWorship namedOath := exegesis namedOath deuteronomy

/-- II-II.89.4, ad 1. Aquinas gives the oath a human subject and a divine witness. The witness grounds its character as an act of religion even where the subject is a human controversy. -/
theorem the_subject_of_testimony_and_the_witness_invoked_can_be_different_in_one_and_the_same_act
    {A : Type}
    (humanSubject divineWitness religiousAct : A → Prop)
    (oath : A)
    (controversy : humanSubject oath)
    (testimony : divineWitness oath)
    (honor : ∀ a, divineWitness a → religiousAct a) :
    ∃ a, humanSubject a ∧ religiousAct a := ⟨oath, controversy, honor oath testimony⟩

/-- II-II.89.4, ad 2. Aquinas answers the objection about offering by applying his prior argument about the higher truth. To ask for confirmation from the divine witness acknowledges superior authority. -/
theorem calling_god_as_the_higher_witness_can_itself_render_honor
    {A : Type}
    (appealsToGod acknowledgesSuperiorTruth exhibitsReverence : A → Prop)
    (oath : A)
    (appeal : appealsToGod oath)
    (confirmation : ∀ a, appealsToGod a → acknowledgesSuperiorTruth a)
    (honor : ∀ a, acknowledgesSuperiorTruth a → exhibitsReverence a) :
    exhibitsReverence oath := Aquinas.OathsAndTestimony.invoking_divine_testimony_acknowledges_superior_truth appealsToGod acknowledgesSuperiorTruth exhibitsReverence oath appeal confirmation honor

/-- II-II.89.4, ad 3. The reply distinguishes an intended benefit to the neighbor from the reverence manifested in securing it. Their conjunction refutes an inference from one end to the exclusion of the other. -/
theorem certifying_a_neighbor_and_honoring_god_can_be_joint_aspects_of_one_undertaking
    {A : Type}
    (certifiesNeighbor honorsGod : A → Prop)
    (oath : A)
    (benefit : certifiesNeighbor oath)
    (reverence : honorsGod oath) :
    ¬ (∀ a, certifiesNeighbor a → ¬ honorsGod a) := fun h => h oath benefit reverence

/-- II-II.89.5, arg. 1. The objection passes the merit of the work done under a vow to a work confirmed by oath. Common membership among acts of religion would suffice only under a general rule about what such acts confer on another deed. -/
theorem the_analogy_from_vowing_needs_the_same_direction_of_reference_to_worship_in_swearing
    {A : Type}
    (religiousAct confersWorshipOnWork : A → Prop)
    (oath : A)
    (religion : religiousAct oath)
    (assumedTransfer : ∀ a, religiousAct a → confersWorshipOnWork a) :
    confersWorshipOnWork oath := assumedTransfer oath religion

/-- II-II.89.5, arg. 2. Jerome names the veneration of the one invoked. The inference about the oath needs a transfer from the worth of the veneration to an instrumental use of it. -/
theorem valuing_the_honor_used_in_an_oath_does_not_make_every_instrumental_use_desirable_in_itself
    {A : Type}
    (usesWorthyVeneration desirableForItself : A → Prop)
    (oath : A)
    (jerome : usesWorthyVeneration oath)
    (transfer : ∀ a, usesWorthyVeneration a → desirableForItself a) :
    desirableForItself oath := transfer oath jerome

/-- II-II.89.5, arg. 3. The objection praises certainty. A case in which the hearer already has adequate grounds separates the availability of additional confirmation from the need for it. -/
theorem the_good_of_confirming_a_claim_does_not_alone_guarantee_a_need_for_each_proposed_confirmation
    {A : Type}
    (suppliesConfirmation necessaryConfirmation : A → Prop)
    (furtherOath : A)
    (extra : suppliesConfirmation furtherOath)
    (sufficientAlready : ¬ necessaryConfirmation furtherOath) :
    ¬ (∀ a, suppliesConfirmation a → necessaryConfirmation a) := fun h => sufficientAlready (h furtherOath extra)

/-- II-II.89.5, s. c.. Sirach and Augustine are adduced against cultivating habitual swearing. The warning restricts gratuitous use where there is no need and the frequency creates a moral danger. -/
theorem the_warning_about_habitual_swearing_rules_out_seeking_oaths_for_their_own_sake
    {A : Type}
    (needlessHabit exposesToFault shouldCultivate : A → Prop)
    (habit : A)
    (practice : needlessHabit habit)
    (sirach : ∀ a, needlessHabit a → exposesToFault a)
    (augustine : ∀ a, needlessHabit a → exposesToFault a → ¬ shouldCultivate a) :
    ¬ shouldCultivate habit := augustine habit practice (sirach habit practice)

/-- II-II.89.5, ad 1. A vow orders an undertaking to divine honor. An oath uses reverence to confirm an undertaking. The two orientations of means to end cannot be identified where their endpoints differ. -/
theorem ordering_a_work_to_worship_and_using_an_appeal_to_worship_to_confirm_a_work_have_opposite_directions
    {G : Type}
    (work worship : G)
    (different : work ≠ worship) :
    (work, worship) ≠ (worship, work) := fun h => different (congrArg Prod.fst h)

/-- II-II.89.5, ad 2. Aquinas takes credibility in this life as the immediate end of the oath. The use of a good means does not identify that good with every end for which it is used. -/
theorem the_veneration_one_uses_can_differ_from_the_immediate_end_one_intends
    {A G : Type}
    (means immediateEnd : A → G)
    (oath : A)
    (divineHonor assurance : G)
    (uses : means oath = divineHonor)
    (aims : immediateEnd oath = assurance)
    (different : divineHonor ≠ assurance) :
    means oath ≠ immediateEnd oath := fun h => different (uses.symm.trans (h.trans aims))

/-- II-II.89.5, ad 3. The reply compares an oath to a medicine in a limited analogy of use. The already proved measure identifies the unwarranted use when an oath is employed beyond the need it answers. -/
theorem a_remedy_whose_worth_depends_on_its_use_can_be_good_in_need_and_improper_when_gratuitous
    {A : Type}
    (usedAsRemedy lacksNeed appropriateUse : A → Prop)
    (oath : A)
    (remedial : usedAsRemedy oath)
    (needless : lacksNeed oath)
    (measure : ∀ a, usedAsRemedy a → appropriateUse a → ¬ lacksNeed a) :
    ¬ appropriateUse oath := Aquinas.OathsAndTestimony.the_end_of_an_oath_limits_when_one_should_seek_it usedAsRemedy lacksNeed appropriateUse oath remedial needless measure

/-- II-II.89.6, arg. 1. The objection takes the prohibition about heaven, earth, Jerusalem and the head to cover created things indiscriminately. Deriving such a rule requires the further universalization of the listed instances. -/
theorem jeromes_reading_of_matthew_lists_created_objects_without_settling_every_way_a_sign_may_be_used
    {S : Type}
    (namedInMatthew creature prohibitedAsInvoked : S → Prop)
    (sign : S)
    (isCreature : creature sign)
    (exhaustive : ∀ s, creature s → namedInMatthew s)
    (jerome : ∀ s, namedInMatthew s → prohibitedAsInvoked s) :
    prohibitedAsInvoked sign := jerome sign (exhaustive sign isCreature)

/-- II-II.89.6, arg. 2. The objector cites a historical disciplinary canon about swearing by a creature. From discipline implying fault one can infer fault in the practice to which the canon actually applies. -/
theorem penalizing_a_specified_clerical_practice_implies_fault_in_that_practice_under_the_objectors_legal_premise
    {A : Type}
    (underCitedDiscipline culpable : A → Prop)
    (practice : A)
    (canon : underCitedDiscipline practice)
    (presupposition : ∀ a, underCitedDiscipline a → culpable a) :
    culpable practice := presupposition practice canon

/-- II-II.89.6, arg. 3. The objection appeals to Romans 1. To prohibit all uses of a created sign it would need every use of the sign to give divine worship to the sign itself. -/
theorem the_exclusion_of_creatures_from_divine_worship_addresses_the_recipient_of_worship
    {S : Type}
    (createdSign namedInOath receivesDivineWorship : S → Prop)
    (object : S)
    (created : createdSign object)
    (norm : ∀ s, createdSign s → ¬ receivesDivineWorship s)
    (identification : ∀ s, namedInOath s → receivesDivineWorship s) :
    ¬ namedInOath object := fun h => norm object created (identification object h)

/-- II-II.89.6, s. c.. The contrary cites Joseph in Genesis and the custom of swearing upon the Gospel. In the latter example the earlier proof identifies the divine witness through the sign that manifests divine truth. -/
theorem the_cited_custom_of_swearing_upon_the_gospel_distinguishes_the_visible_sign_from_the_principal_witness
    {S P : Type}
    (manifests invokesThrough : S → P → Prop)
    (principalWitness : P → Prop)
    (gospel : S)
    (god : P)
    (revelation : manifests gospel god)
    (invocation : ∀ s p, manifests s p → invokesThrough s p)
    (witness : principalWitness god) :
    ∃ p, invokesThrough gospel p ∧ principalWitness p := Aquinas.OathsAndTestimony.an_oath_upon_the_gospel_can_refer_to_the_divine_witness manifests invokesThrough principalWitness gospel god revelation invocation witness

/-- II-II.89.6, ad 1. The reply construes Matthew as excluding divine honor to a creature. Within his interpretation a case which merely names a sign does not fall under the prohibition unless it accords that honor. -/
theorem on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself
    {A : Type}
    (namesCreatedSign givesSignDivineHonor prohibitedByThisReading : A → Prop)
    (invocation : A)
    (named : namesCreatedSign invocation)
    (distinction : ¬ givesSignDivineHonor invocation)
    (interpretation : ∀ a, prohibitedByThisReading a → givesSignDivineHonor a) :
    namesCreatedSign invocation ∧ ¬ prohibitedByThisReading invocation := ⟨named, fun h => distinction (interpretation invocation h)⟩

/-- II-II.89.6, ad 2. The source refers back to the preceding reply. Reapplying that limitation to the censure, one can name a creature without incurring the censure on this particular ground. -/
theorem the_second_reply_applies_the_same_distinction_to_the_historical_canonical_censure
    {A : Type}
    (namesCreatedSign givesSignDivineHonor censuredOnThisGround : A → Prop)
    (reference : A)
    (named : namesCreatedSign reference)
    (mediated : ¬ givesSignDivineHonor reference)
    (restriction : ∀ a, censuredOnThisGround a → givesSignDivineHonor a) :
    namesCreatedSign reference ∧ ¬ censuredOnThisGround reference := on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself namesCreatedSign givesSignDivineHonor censuredOnThisGround reference named mediated restriction

/-- II-II.89.6, ad 3. Aquinas reads Exodus 23 about the names of other gods in terms of the witness invoked. Naming a sign can coexist with directing divine worship only to God. -/
theorem the_testimony_invoked_determines_the_recipient_of_worship_independently_of_the_created_sign
    {S P : Type}
    (named : S → Prop)
    (receivesWorship : P → Prop)
    (sign : S)
    (god other : P)
    (signUsed : named sign)
    (solely : ∀ p, receivesWorship p → p = god)
    (distinction : other ≠ god) :
    named sign ∧ ¬ receivesWorship other := ⟨signUsed, fun h => distinction (solely other h)⟩

end Aquinas.ReligiousHonorAndTheUseOfVisibleSignsDisputed
