import Scholasticism.Aquinas.ConditionalPurposeTheMarianVowAndTheGoodOffered

namespace Aquinas.BetrothalMutualConsentAndTheEducationOfTheChild

/-- III.29.1, arg. 1. The objection moves from a customary end of betrothal to a necessary intention of every person betrothed. Given that rule, Mary’s settled renunciation would exclude betrothal. -/
theorem ordering_marriage_to_an_act_makes_betrothal_incompatible_with_its_renunciation_only_under_a_rule_of_intention
    {P : Type}
    (betrothed intendsUse : P → Prop)
    (mary : P)
    (renounces : ¬ intendsUse mary)
    (endRule : ∀ p, betrothed p → intendsUse p) :
    ¬ betrothed mary := fun yes => renounces (endRule _ yes)

/-- III.29.1, ad 1. Aquinas describes trust in divine help together with submission of Mary’s will to God’s disposition. Lombard’s distinction of conditional obedience from desire rejects the objection’s premise without denying the betrothal. -/
theorem submission_to_a_divine_disposition_does_not_make_betrothal_evidence_of_an_intention_to_use_the_marriage
    {P : Type}
    (mary : P)
    (purpose submits desiresUnion instruction complies betrothed : P → Prop)
    (intention : purpose mary)
    (submission : submits mary)
    (fidelity : ∀ p, submits p → instruction p → complies p)
    (abstention : ¬ desiresUnion mary)
    (pledge : betrothed mary) :
    (betrothed mary ∧ purpose mary ∧ (instruction mary → complies mary)) ∧ ¬ (∀ p, betrothed p → desiresUnion p) := by
  have prior := Lombard.the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity mary purpose submits desiresUnion instruction complies intention submission fidelity abstention
  exact ⟨⟨pledge,prior.1⟩,fun stated => abstention (stated _ pledge)⟩

/-- III.29.1, arg. 2. Augustine compares the birth with Christ’s later passage through closed doors. The objection then treats the nativity as a sign whose confirming office requires general visibility. Its conclusion depends on applying that rule to the present case. -/
theorem an_argument_from_the_publicity_of_confirming_miracles_depends_on_classifying_this_birth_as_a_public_confirmation
    {E : Type}
    (confirms shouldBeManifest fittinglyVeiled : E → Prop)
    (birth : E)
    (classification : confirms birth)
    (sign : ∀ e, confirms e → shouldBeManifest e)
    (opposed : ∀ e, shouldBeManifest e → ¬ fittinglyVeiled e) :
    ¬ fittinglyVeiled birth := opposed _ (sign _ classification)

/-- III.29.1, ad 2. Aquinas distinguishes miracles believed, including the virgin birth and resurrection, from those given to confirm faith. In his account of this case the first category admits hiddenness. The argument does not make the categories mutually exclusive for all purposes. -/
theorem an_event_proposed_as_an_object_of_faith_need_not_have_the_publicity_required_of_a_sign_confirming_faith
    {E : Type}
    (objectOfFaith confirms publiclyManifest : E → Prop)
    (birth sign : E)
    (birthClaim : objectOfFaith birth ∧ ¬ publiclyManifest birth)
    (confirming : confirms sign)
    (office : ∀ e, confirms e → publiclyManifest e) :
    publiclyManifest sign ∧ ¬ (∀ e, objectOfFaith e → publiclyManifest e) := ⟨office _ confirming,fun all => birthClaim.2 (all _ birthClaim.1)⟩

/-- III.29.1, arg. 3. The objection puts the demons’ perceptiveness beside the later recognition in Mark 1. An inference backwards to the birth presupposes continuity of knowledge across the two times. -/
theorem the_confession_reported_in_mark_establishes_later_recognition_but_requires_another_premise_to_date_it_to_infancy
    {T : Type}
    (recognizes : T → Prop)
    (infancy later : T)
    (mark : recognizes later)
    (continuity : recognizes later → recognizes infancy) :
    recognizes infancy := continuity mark

/-- III.29.1, ad 3. Aquinas invokes Augustine on divine restriction of created agency and distinguishes infancy from later public ministry. A limit on actual perception during infancy is consistent both with a natural capacity and with later recognition. Ambrose’s further reading shifts attention to worldly rulers. -/
theorem a_capacity_for_perception_and_later_recognition_can_coexist_with_an_earlier_limit_on_knowledge
    {T : Type}
    (capacity limited recognizes : T → Prop)
    (infancy later : T)
    (power : capacity infancy)
    (limit : limited infancy)
    (restraint : ∀ t, limited t → ¬ recognizes t)
    (laterWitness : recognizes later) :
    (capacity infancy ∧ ¬ recognizes infancy) ∧ recognizes later := ⟨⟨power,restraint _ limit⟩,laterWitness⟩

/-- III.29.1, arg. 4. The objection supposes that the only legally relevant status was an existing espousal. On that assumption an unmarried woman would be outside the category. The proof isolates the premise Aquinas disputes in his reading of the law. -/
theorem the_objection_to_jeromes_reason_assumes_the_historical_charge_was_possible_only_against_a_married_or_betrothed_woman
    {P : Type}
    (espoused liableToCharge : P → Prop)
    (woman : P)
    (free : ¬ espoused woman)
    (restricted : ∀ p, liableToCharge p → espoused p) :
    ¬ liableToCharge woman := fun charge => free (restricted _ charge)

/-- III.29.1, ad 4. Aquinas reads Deuteronomy 22 as including a woman living in her father’s household in expectation of marriage. A member of this separately specified class can fall within his historical interpretation without being espoused. The alternative interpretive proposals refer to priestly lineage or reputational harm. -/
theorem a_distinct_status_addressed_by_deuteronomy_undercuts_the_exclusive_premise_of_the_legal_objection
    {P : Type}
    (inHouse espoused coveredByText : P → Prop)
    (instanceAtIssue : P)
    (circumstance : inHouse instanceAtIssue ∧ ¬ espoused instanceAtIssue)
    (interpretation : ∀ p, inHouse p → coveredByText p) :
    coveredByText instanceAtIssue ∧ ¬ (∀ p, coveredByText p → espoused p) := by
  have scope := interpretation _ circumstance.1
  exact ⟨scope,fun all => circumstance.2 (all _ scope)⟩

/-- III.29.1, s. c.. Matthew supplies the betrothal to Joseph and Luke describes the recipient of Gabriel’s message as an espoused virgin. Identifying their subjects yields a single witness to the conjunction, without yet proving the considerations of fittingness. -/
theorem luke_and_matthew_refer_the_espousal_to_the_same_mother_in_their_accounts_of_the_annunciation_and_birth
    {P : Type}
    (betrothed virgin : P → Prop)
    (matthewsMary lukesMary : P)
    (matthew : betrothed matthewsMary)
    (luke : virgin lukesMary)
    (common : matthewsMary = lukesMary) :
    ∃ p, betrothed p ∧ virgin p := ⟨lukesMary,common ▸ matthew,luke⟩

/-- III.29.2, arg. 1. The objection understands Jerome’s description of Joseph as guardian to exclude husband in every sense. Combined with marriage’s requirement of being a husband, that interpretation would exclude marriage. -/
theorem jeromes_preference_for_the_term_guardian_excludes_marriage_only_if_it_absorbs_every_sense_of_husband
    {P : Type}
    (guardian husband married : P → Prop)
    (joseph : P)
    (office : guardian joseph)
    (privation : ∀ p, guardian p → ¬ husband p)
    (necessary : ∀ p, married p → husband p) :
    ¬ married joseph := fun h => privation _ office (necessary _ h)

/-- III.29.2, ad 1. Aquinas reads Jerome’s contrasting title with respect to the act of consummation. The article’s first-perfection theorem gives the bond through consent. Its use here distinguishes a guardian’s marital status from this specifically qualified sense of husband. -/
theorem jesus_guardian_can_be_marys_husband_by_the_form_of_marriage_while_lacking_its_bodily_exercise
    {U : Type}
    (union : U)
    (consent bond bodily guardian : U → Prop)
    (agreement : consent union)
    (form : ∀ u, consent u → bond u)
    (continence : ¬ bodily union)
    (protection : guardian union) :
    (guardian union ∧ bond union) ∧ ¬ bodily union := by
  have first := Aquinas.Tertia.a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise U union consent bond bodily agreement form continence
  exact ⟨⟨protection,first.1⟩,first.2⟩

/-- III.29.2, arg. 2. Jerome cautions his readers about the meaning of the spousal terms. The objection supposes the nuptials being denied constitute marriage. Only under that construal does absence of the further event imply absence of marriage. -/
theorem the_supposed_incompatibility_of_betrothal_and_real_marriage_requires_nuptials_to_mean_an_indispensable_further_event
    {U : Type}
    (nuptials trueMarriage : U → Prop)
    (household : U)
    (absent : ¬ nuptials household)
    (essential : ∀ u, trueMarriage u → nuptials u) :
    ¬ trueMarriage household := fun h => absent (essential _ h)

/-- III.29.2, ad 2. Aquinas construes nuptials here as bodily union. The first-perfection result supplies a case with a true bond and without bodily union. An interpretation in which the term denotes that act cannot disprove the bond. -/
theorem reading_jeromes_nuptials_as_bodily_union_preserves_the_true_bond_while_denying_the_act
    {U : Type}
    (family : U)
    (consent bond bodily nuptialsHere : U → Prop)
    (agreement : consent family)
    (form : ∀ u, consent u → bond u)
    (continence : ¬ bodily family)
    (usage : ∀ u, nuptialsHere u → bodily u) :
    bond family ∧ ¬ nuptialsHere family := by
  have prior := Aquinas.Tertia.a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise U family consent bond bodily agreement form continence
  exact ⟨prior.1,fun word => prior.2 (usage _ word)⟩

/-- III.29.2, arg. 3. The objection construes Joseph’s decision not to expose Mary as postponement of taking her home and of the ceremony. The inference to no true marriage also treats ceremony as indispensable to the bond. -/
theorem remigiuss_reading_requires_a_further_step_from_the_absence_of_a_celebration_to_absence_of_a_marriage
    {U : Type}
    (ceremony bond : U → Prop)
    (family : U)
    (postponed : ¬ ceremony family)
    (prerequisite : ∀ u, bond u → ceremony u) :
    ¬ bond family := fun h => postponed (prerequisite _ h)

/-- III.29.2, ad 3. Aquinas prefers Chrysostom’s reading that Mary was already received in the household, whereas solemn celebration was still to come. On this reading traducere concerns public exposure. Aquinas reports the rival view as well. The formal result distinguishes residence, first troth and ceremony in the preferred construction. -/
theorem chrysostoms_reading_separates_living_in_the_house_and_first_troth_from_the_later_solemn_celebration
    {U : Type}
    (atHome troth title solemn : U → Prop)
    (family : U)
    (household : atHome family ∧ troth family)
    (firstPledge : ∀ u, troth u → title u)
    (earlier : ¬ solemn family) :
    (atHome family ∧ title family) ∧ ¬ (∀ u, atHome u → title u → solemn u) := by
  have name := firstPledge _ household.2
  exact ⟨⟨household.1,name⟩,fun all => earlier (all _ household.1 name)⟩

/-- III.29.2, s. c.. Augustine’s Harmony of the Gospels explicitly speaks of the continuing marriage of spouses who by mutual consent abstain. The positive case prevents turning the fact of a real bond into a universal ground for inferring bodily union. -/
theorem augustines_counterexample_to_compulsory_consummation_exhibits_mutual_continence_with_a_real_bond
    {U : Type}
    (agreedContinence married bodily : U → Prop)
    (family : U)
    (word : agreedContinence family ∧ married family)
    (observing : ∀ u, agreedContinence u → ¬ bodily u) :
    married family ∧ ¬ (∀ u, married u → bodily u) := ⟨word.2,fun all => observing _ word.1 (all _ word.2)⟩

/-- III.29.2, co.. Augustine’s description of offspring, fidelity and sacrament occurs in Lombard IV.30 c.2 and in the Summa. Aquinas separately distinguishes generating from educating the child. His argument permits the work of education and the three goods to be present where bodily consummation is absent. -/
theorem the_three_nuptial_goods_and_the_work_of_raising_the_child_do_not_require_the_spouses_to_have_begotten_him_together
    {U : Type}
    (family : U)
    (offspring fidelity bond bodily raising servesEnd : U → Prop)
    (child : offspring family)
    (faith : fidelity family)
    (permanence : bond family)
    (continence : ¬ bodily family)
    (nurture : raising family)
    (education : ∀ u, raising u → servesEnd u) :
    (servesEnd family ∧ ¬ bodily family) ∧ ¬ (∀ u, offspring u → fidelity u → bond u → bodily u) := by
  have prior := Lombard.the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case family offspring fidelity bond bodily child faith permanence continence
  exact ⟨⟨education _ nurture,continence⟩,prior⟩

end Aquinas.BetrothalMutualConsentAndTheEducationOfTheChild
