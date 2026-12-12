import Scholasticism.Aquinas.IntercessorsAndConditionalRequestsForTemporalGoodsDisputed

namespace Aquinas.CommonPrayerAndTheObjectsOfImprecationDisputed

/-- II-II.83.7, arg. 1. The objector observes that the Lord’s Prayer asks for our bread. Exclusivity for the individual would require the group represented by this us to contain only the speaker. -/
theorem the_objection_reads_the_plural_us_as_if_it_limited_each_speaker_to_himself
    {P : Type}
    (representedByUs : P → Prop)
    (speaker other : P)
    (another : representedByUs other)
    (difference : other ≠ speaker) :
    ¬ (∀ p, representedByUs p → p = speaker) := fun h => difference (h other another)

/-- II-II.83.7, arg. 2. The objection reads Augustine on John 16 as conditioning assured receipt on asking for oneself. Forbidding other prayer requires every permissible prayer to secure its request without fail. -/
theorem a_condition_for_unfailing_receipt_becomes_a_prohibition_on_intercession_only_if_its_scope_is_extended
    {A : Type}
    (forOneself assuredReceipt permissible : A → Prop)
    (intercession : A)
    (other : ¬ forOneself intercession)
    (augustine : ∀ a, assuredReceipt a → forOneself a)
    (transfer : ∀ a, permissible a → assuredReceipt a) :
    ¬ permissible intercession := fun h => other (augustine intercession (transfer intercession h))

/-- II-II.83.7, arg. 3. The objection extends Jeremiah’s prohibition to sinners generally and presumes the good have no need of others’ prayers. Under that exhaustive dichotomy, neither class would call for intercession. -/
theorem the_objection_from_jeremiah_marks_off_two_classes_only_by_generalizing_a_specific_prohibition
    {P : Type}
    (sinner justPerson oughtPrayFor : P → Prop)
    (division : ∀ p, sinner p ∨ justPerson p)
    (jeremiahGeneralized : ∀ p, sinner p → ¬ oughtPrayFor p)
    (noNeed : ∀ p, justPerson p → ¬ oughtPrayFor p) :
    ∀ p, ¬ oughtPrayFor p := fun p => (division p).elim (jeremiahGeneralized p) (noNeed p)

/-- II-II.83.7, s. c.. The contrary cites the reciprocal injunction in James 5. Another person in the addressed community supplies the object of an authorized intercession. -/
theorem james_directs_members_of_the_community_to_pray_for_one_another
    {P : Type}
    (fellowMember mayPrayFor : P → Prop)
    (neighbor : P)
    (membership : fellowMember neighbor)
    (james : ∀ p, fellowMember p → mayPrayFor p) :
    mayPrayFor neighbor := james neighbor membership

/-- II-II.83.7, ad 1. Cyprian contrasts our Father and give us with exclusively singular forms. The person speaking can include the whole community, hence an individual other than the speaker. -/
theorem cyprians_reading_of_our_and_us_includes_another_member_in_one_persons_prayer
    {P : Type}
    (community represented : P → Prop)
    (speaker neighbor : P)
    (inCommunity : community neighbor)
    (plural : ∀ p, community p → represented p)
    (distinctPersons : neighbor ≠ speaker) :
    ∃ p, represented p ∧ p ≠ speaker := ⟨neighbor, plural neighbor inCommunity, distinctPersons⟩

/-- II-II.83.7, ad 2. Aquinas distinguishes merit from unfailing impetration. A hindrance in the beneficiary can prevent the gift while the act of charity has merit for the petitioner. -/
theorem a_charitable_intercession_can_merit_for_the_person_praying_when_its_requested_effect_is_blocked_for_another
    {A : Type}
    (fromCharity beneficiaryImpeded meritsForPetitioner obtainsForBeneficiary : A → Prop)
    (prayer : A)
    (love : fromCharity prayer)
    (obstacle : beneficiaryImpeded prayer)
    (merit : ∀ a, fromCharity a → meritsForPetitioner a)
    (obstruction : ∀ a, beneficiaryImpeded a → ¬ obtainsForBeneficiary a) :
    meritsForPetitioner prayer ∧ ¬ obtainsForBeneficiary prayer := ⟨merit prayer love, obstruction prayer obstacle⟩

/-- II-II.83.7, ad 3. Aquinas cites Augustine on the limits of human knowledge of predestination. A rule requiring known final rejection as a warrant for withholding intercession has no such warrant for the living person under that premise. -/
theorem the_inability_to_identify_the_final_state_of_a_living_person_defeats_a_rule_of_exclusion_based_on_knowing_it
    {P : Type}
    (living knownFinallyRejected warrantedToWithhold : P → Prop)
    (person : P)
    (alive : living person)
    (augustine : ∀ p, living p → ¬ knownFinallyRejected p)
    (exclusion : ∀ p, warrantedToWithhold p → knownFinallyRejected p) :
    ¬ warrantedToWithhold person := fun h => augustine person alive (exclusion person h)

/-- II-II.83.8, arg. 1. The objection combines Romans on Scripture written for instruction with the psalm’s imprecatory language. Its conclusion requires treating that language as a directive to imitate. -/
theorem an_imprecatory_psalm_is_a_general_rule_for_action_only_under_a_particular_reading_of_its_speech
    {T : Type}
    (soundsImprecatory instructsToImitate : T → Prop)
    (psalm : T)
    (language : soundsImprecatory psalm)
    (hermeneutic : ∀ t, soundsImprecatory t → instructsToImitate t) :
    instructsToImitate psalm := hermeneutic psalm language

/-- II-II.83.8, arg. 2. The objector cites Revelation 6 on the martyrs asking for vindication. The inference turns on identifying the object of the request with harm considered for its own sake. -/
theorem the_apocalypse_objection_construes_the_martyrs_appeal_as_desire_for_the_enemys_harm_as_such
    {A : Type}
    (requestsVindication desiresHarmAsSuch : A → Prop)
    (martyrsPrayer : A)
    (apocalypse : requestsVindication martyrsPrayer)
    (proposedReading : ∀ a, requestsVindication a → desiresHarmAsSuch a) :
    desiresHarmAsSuch martyrsPrayer := proposedReading martyrsPrayer apocalypse

/-- II-II.83.8, arg. 3. The objector appeals to consistency between action and prayer. Its negative conclusion requires opposing a wrong and willing the person’s good to have incompatible aims. -/
theorem the_objection_about_consistency_assumes_that_opposition_to_a_wrong_and_concern_for_a_person_have_incompatible_ends
    {P : Type}
    (opposesWrong praysForGood : P → Prop)
    (agent : P)
    (opposition : opposesWrong agent)
    (incompatibility : ∀ p, opposesWrong p → ¬ praysForGood p) :
    ¬ praysForGood agent := incompatibility agent opposition

/-- II-II.83.8, s. c.. Aquinas cites Matthew 5 as explicitly including persecutors in the scope of prayer. -/
theorem the_matthean_precept_extends_prayer_to_the_person_who_persecutes
    {P : Type}
    (persecutes commandedToPrayFor : P → Prop)
    (neighbor : P)
    (hostility : persecutes neighbor)
    (matthew : ∀ p, persecutes p → commandedToPrayFor p) :
    ∃ p, persecutes p ∧ commandedToPrayFor p := ⟨neighbor, hostility, matthew neighbor hostility⟩

/-- II-II.83.8, ad 1. Among four readings Aquinas cites Augustine’s explanation that an imprecatory form can predict a future event. A prediction in that form need not express personal hostility. -/
theorem the_prophetic_reading_of_an_imprecation_already_prevents_grammatical_form_from_deciding_its_moral_intention
    {T : Type}
    (imprecatoryForm predicts expressesPersonalHostility : T → Prop)
    (propheticText : T)
    (form : imprecatoryForm propheticText)
    (prophecy : predicts propheticText)
    (motive : ¬ expressesPersonalHostility propheticText) :
    (∃ t, imprecatoryForm t ∧ predicts t) ∧ ¬ (∀ t, imprecatoryForm t → expressesPersonalHostility t) := ⟨⟨propheticText, form, prophecy⟩, fun h => motive (h propheticText form)⟩

/-- II-II.83.8, ad 2. The reply follows Augustine concerning the downfall of the reign of sin and offers the cry of Abel’s blood as another reading. Aquinas specifies divine justice as the object of the saints’ joy. -/
theorem rejoicing_in_justice_accomplished_is_distinguishable_from_delighting_in_anothers_suffering
    {P G : Type}
    (rejoicesIn : P → G → Prop)
    (martyr : P)
    (justice suffering : G)
    (objectOfJoy : rejoicesIn martyr justice)
    (distinctAim : ¬ rejoicesIn martyr suffering) :
    justice ≠ suffering := fun h => distinctAim (h ▸ objectOfJoy)

/-- II-II.83.8, ad 3. Aquinas’s moral account appeals to correction and the good of the person and others. If action and prayer have that same end there is no opposition of final objects. -/
theorem opposition_to_wrong_and_intercession_can_share_the_end_of_the_persons_correction
    {A G : Type}
    (intendedEnd : A → G)
    (response intercession : A)
    (correction : G)
    (action : intendedEnd response = correction)
    (prayer : intendedEnd intercession = correction) :
    intendedEnd response = intendedEnd intercession := action.trans prayer.symm

end Aquinas.CommonPrayerAndTheObjectsOfImprecationDisputed
