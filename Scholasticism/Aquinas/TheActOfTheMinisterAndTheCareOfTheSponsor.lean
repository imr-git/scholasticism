import Scholasticism.Aquinas.OrdinaryOfficeAndBaptismInNecessity

namespace Aquinas.TheActOfTheMinisterAndTheCareOfTheSponsor

/-- III.67.5, arg. 1. The objection applies the maxim about possession and giving to the baptizer. Its force requires that any person who administers the sacrament give it as its own possessor. This is the premise that the distinction of principal and instrument challenges. -/
theorem the_rule_that_a_person_cannot_give_what_he_lacks_excludes_an_unbaptized_minister_only_on_a_particular_reading_of_giving
    {P : Type}
    (minister : P)
    (baptized canAdminister : P → Prop)
    (lack : ¬ baptized minister)
    (maximRead : ∀ p, canAdminister p → baptized p) :
    ¬ canAdminister minister := fun h => lack (maximRead _ h)

/-- III.67.5, ad 1. Aquinas appeals to Nicholas’s insistence that the baptism is Christ’s. The determination’s result distinguishes the minister’s status, intention and performed form. A valid act on the stated assumptions supplies a counterexample to the objection’s reading of the maxim. -/
theorem a_minister_can_act_in_an_outward_capacity_while_the_principal_gives_the_effect_without_the_ministers_prior_baptism
    {P : Type}
    (minister : P)
    (baptized intendsChurch formGiven valid : P → Prop)
    (lack : ¬ baptized minister)
    (will : intendsChurch minister)
    (formula : formGiven minister)
    (criterion : ∀ p, intendsChurch p → formGiven p → valid p) :
    ¬ (∀ p, valid p → baptized p) := by
  have caseGiven := Aquinas.Tertia.an_unbaptized_minister_can_act_with_the_churchs_intention_and_required_form P minister baptized intendsChurch formGiven valid lack will formula criterion
  exact fun all => caseGiven.2 (all _ caseGiven.1)

/-- III.67.5, arg. 2. The objection assumes that one can act in ecclesial ministry only by belonging to the Church in reality or by sacrament. The reply distinguishes an additional relation through intention and likeness of act. -/
theorem the_need_for_an_ecclesial_ministry_would_exclude_every_unbaptized_person_if_sacramental_membership_were_its_only_basis
    {P : Type}
    (minister : P)
    (member ministers : P → Prop)
    (outside : ¬ member minister)
    (restriction : ∀ p, ministers p → member p) :
    ¬ ministers minister := fun h => outside (restriction _ h)

/-- III.67.5, ad 2. For Aquinas the minister intends what the Church does and observes its form. Those conditions give a relation to the Church by intention and similarity of action while leaving the personal status of the minister distinct. -/
theorem intention_and_performance_can_relate_an_act_to_the_church_even_where_the_agent_lacks_sacramental_membership
    {P : Type}
    (minister : P)
    (member intends usesForm ecclesialAct : P → Prop)
    (outside : ¬ member minister)
    (actGiven : intends minister ∧ usesForm minister)
    (criterion : ∀ p, intends p → usesForm p → ecclesialAct p) :
    ecclesialAct minister ∧ ¬ (∀ p, ecclesialAct p → member p) := by
  have actual := criterion _ actGiven.1 actGiven.2
  exact ⟨actual,fun all => outside (all _ actual)⟩

/-- III.67.5, arg. 3. The objection compares giving any sacrament with receiving another. Its inference depends on the claim that whoever can minister baptism can receive that other sacrament. The reply refers to the distinctive necessity of baptism. -/
theorem inability_to_receive_a_different_sacrament_would_rule_out_conferment_only_if_these_two_roles_were_ordered_without_exception
    {P : Type}
    (minister : P)
    (givesBaptism receivesOther : P → Prop)
    (ineligible : ¬ receivesOther minister)
    (proposed : ∀ p, givesBaptism p → receivesOther p) :
    ¬ givesBaptism minister := fun h => ineligible (proposed _ h)

/-- III.67.5, ad 3. Aquinas makes necessity specific to this rite. Thus the two conditions compared by the objection need not coincide. The counterexample needs a person eligible to minister in necessity who remains ineligible to receive another rite. -/
theorem the_emergency_concession_for_baptism_can_coexist_with_an_independent_condition_for_receiving_another_sacrament
    {P : Type}
    (minister : P)
    (baptized canBaptizeInNeed receivesOther : P → Prop)
    (caseGiven : canBaptizeInNeed minister ∧ ¬ baptized minister)
    (reception : ∀ p, receivesOther p → baptized p) :
    ¬ (∀ p, canBaptizeInNeed p → receivesOther p) := fun all => caseGiven.2 (reception _ (all _ caseGiven.1))

/-- III.67.5, s. c.. The very same sentence appears at Lombard IV.5 c.1. Aquinas reads pagan in this context as excluding a baptized minister. Under this lexical premise the testimony provides a counterexample to requiring prior baptism of whoever ministers. -/
theorem the_authority_transmitted_under_isidore_locates_the_gift_in_the_spirit_although_the_human_minister_is_identified_as_a_pagan
    {P : Type}
    (minister : P)
    (pagan baptized ministers : P → Prop)
    (testimony : pagan minister ∧ ministers minister)
    (usage : ∀ p, pagan p → ¬ baptized p) :
    ∃ p, ministers p ∧ ¬ baptized p := ⟨minister,testimony.2,usage _ testimony.1⟩

/-- III.67.5, co.. Aquinas distinguishes Augustine’s suspension of judgment, Nicholas’s response about someone of uncertain Christian status, and Gregory’s direction which Aquinas construes as a case of defective form. The proof exhibits the nonrepetition rule in either possible history under the same form, without inferring the minister’s actual status. -/
theorem uncertainty_about_the_ministers_status_leaves_the_papal_nonrepetition_ruling_determinate_on_the_received_form
    {C : Type}
    (first second : C)
    (ministerBaptized usesForm repeatNeeded : C → Prop)
    (alternatives : ministerBaptized first ∧ ¬ ministerBaptized second)
    (common : usesForm first ∧ usesForm second)
    (nicholas : ∀ c, usesForm c → ¬ repeatNeeded c) :
    (¬ repeatNeeded first ∧ ¬ repeatNeeded second) ∧ ¬ (∀ c, usesForm c → ministerBaptized c) := ⟨⟨nicholas _ common.1,nicholas _ common.2⟩,fun all => alternatives.2 (all _ common.2)⟩

/-- III.67.6, arg. 1. The objection reasons that what one can do many can do together, with moving a boat as its example. Its application requires that a rule of combined natural agency also govern a ministry representing another agent. -/
theorem cooperative_action_in_a_case_such_as_drawing_a_boat_does_not_generalize_without_a_principle_governing_every_kind_of_agency
    {A : Type}
    (baptism : A)
    (byOne byManyTogether : A → Prop)
    (individual : byOne baptism)
    (generalization : ∀ a, byOne a → byManyTogether a) :
    byManyTogether baptism := generalization _ individual

/-- III.67.6, ad 1. Aquinas restricts the objection’s rule to agents acting by their own power. An instrumental ministry under Christ falls outside that scope. The restriction precludes applying the rule solely by observing that a single minister can act. -/
theorem the_rule_about_agency_through_ones_own_power_leaves_open_the_instrumental_case_of_acting_in_christs_person
    {A : Type}
    (actGiven : A)
    (byOne actsByOwnPower : A → Prop)
    (individual : byOne actGiven)
    (instrument : ¬ actsByOwnPower actGiven) :
    ¬ (∀ a, byOne a → actsByOwnPower a) := fun all => instrument (all _ individual)

/-- III.67.6, arg. 2. The objection treats one acting on many and many acting on one as ordered by difficulty. Its conclusion requires that exchanging the roles preserves possibility in the case of baptism. -/
theorem interchanging_a_plurality_of_recipients_and_a_plurality_of_agents_requires_the_roles_to_be_symmetric
    {C : Type}
    (caseGiven : C)
    (oneForMany manyForOne : C → Prop)
    (recipients : oneForMany caseGiven)
    (interchange : ∀ c, oneForMany c → manyForOne c) :
    manyForOne caseGiven := interchange _ recipients

/-- III.67.6, ad 2. Aquinas appeals to the plural recipients in Matthew 28. A single minister under the one Christ can address several people in urgent necessity. The shared minister leaves the recipients numerically distinct. -/
theorem several_recipients_can_each_receive_a_single_baptism_from_one_principal_without_interchanging_their_role_with_that_of_minister
    {P M : Type}
    (first second : P)
    (oneMinister : M)
    (receivedFrom : P → M → Prop)
    (different : first ≠ second)
    (gift : receivedFrom first oneMinister ∧ receivedFrom second oneMinister) :
    ¬ (∀ x y m, receivedFrom x m → receivedFrom y m → x = y) := fun all => different (all _ _ _ gift.1 gift.2)

/-- III.67.6, arg. 3. The objection proposes distributing the form and matter between two people. Their separate capacities produce an eligible candidate only if the power belongs to the collective whenever each operation occurs somewhere. -/
theorem urgency_would_validate_a_split_ministry_if_the_required_actions_could_be_combined_without_a_common_agent
    {P : Type}
    (speaks washes completes : P → Prop)
    (speech : ∃ p, speaks p)
    (matter : ∃ p, washes p)
    (combination : (∃ p, speaks p) → (∃ p, washes p) → ∃ p, completes p) :
    ∃ p, completes p := combination speech matter

/-- III.67.6, ad 3. This repeats the earlier example in the account of the words of baptism. Aquinas compares calling the authors of separate parts the writers of the whole book by synecdoche. Distribution of the two elements leaves neither agent personally performing the whole act. -/
theorem the_distinct_acts_of_speaking_and_washing_do_not_complete_either_ministers_baptism_when_they_are_apportioned
    {P : Type}
    (speaker washer : P)
    (saysWords washes completes : P → Prop)
    (speakerOnly : saysWords speaker ∧ ¬ washes speaker)
    (washerOnly : washes washer ∧ ¬ saysWords washer)
    (criterion : ∀ p, completes p → saysWords p ∧ washes p) :
    (¬ completes speaker ∧ ¬ completes washer) ∧ (∃ p, saysWords p) ∧ (∃ p, washes p) := Aquinas.TheKindOfWaterAndTheMeaningOfTheBaptismalForm.a_division_of_washing_and_speaking_between_two_agents_does_not_supply_a_single_agent_performing_both speaker washer saysWords washes completes speakerOnly washerOnly criterion

/-- III.67.6, s. c.. The contrary argument appeals to the unity of an agent’s action. Aquinas tests its scope in the determination by distinguishing two exterior ministers from the one interior principal. This conclusion concerns the common principal. It leaves his judgment on the ministers’ intention to the following argument. -/
theorem the_inference_from_two_ministers_to_two_principal_baptizers_fails_when_both_are_instruments_of_the_same_christ
    {P C : Type}
    (first second : P)
    (christ : C)
    (principal : P → C)
    (distinct : first ≠ second)
    (one : principal first = christ)
    (same : principal second = christ) :
    first ≠ second ∧ principal first = principal second := Aquinas.Tertia.two_external_ministers_need_not_imply_two_principal_baptizers P C first second principal christ distinct one same

/-- III.67.6, co.. Aquinas rejects one argument against the joint form by observing the wider verbal difference of an accepted Greek form. He instead examines what the plural subject expresses. The proof distinguishes the rejected criterion of textual similarity from the condition concerning represented ministerial agency. -/
theorem the_greek_passive_disproves_rejection_by_verbal_dissimilarity_alone_while_joint_intention_remains_a_separate_question
    {F : Type}
    (greek plural : F)
    (unlikeLatin jointIntention valid : F → Prop)
    (greekUse : unlikeLatin greek ∧ valid greek)
    (pluralMeaning : jointIntention plural)
    (representation : ∀ f, jointIntention f → ¬ valid f) :
    (¬ (∀ f, unlikeLatin f → ¬ valid f)) ∧ ¬ valid plural := ⟨fun all => all _ greekUse.1 greekUse.2,representation _ pluralMeaning⟩

/-- III.67.7, arg. 1. Matthew 3 depicts Christ coming out of the water. Without an additional principle of exact correspondence, the absence of a sponsor in Christ’s case cannot settle the need for instruction after the baptism of another. -/
theorem requiring_every_feature_of_disciples_baptism_to_be_displayed_in_christs_own_would_exclude_a_sponsor
    {P : Type}
    (christ disciple : P)
    (needsSponsor : P → Prop)
    (christCase : ¬ needsSponsor christ)
    (conformity : ∀ p, needsSponsor p → needsSponsor christ) :
    ¬ needsSponsor disciple := fun h => christCase (conformity _ h)

/-- III.67.7, ad 1. Aquinas says Christ was baptized to regenerate others. The formative need addressed by sponsorship belongs to the novice entering a new life. Those conditions distinguish the paradigmatic case from the recipient under instruction. -/
theorem christs_purpose_in_his_baptism_differs_from_a_novices_need_for_spiritual_formation
    {P : Type}
    (christ novice : P)
    (entersAsNovice needsFormation : P → Prop)
    (different : ¬ entersAsNovice christ ∧ entersAsNovice novice)
    (education : ∀ p, entersAsNovice p → needsFormation p) :
    christ ≠ novice ∧ needsFormation novice := ⟨fun eqn => different.1 (eqn ▸ different.2),education _ different.2⟩

/-- III.67.7, arg. 2. The objection takes the minister and water under a parental analogy. It extends an account of what is required for birth to the offices accompanying birth and subsequent instruction. That extension needs an additional premise. -/
theorem accounting_for_the_sources_of_birth_would_exhaust_baptismal_roles_only_if_no_distinct_office_of_nurture_were_needed
    {R : Type}
    (sponsor : R)
    (causesBirth neededForCare : R → Prop)
    (outside : ¬ causesBirth sponsor)
    (exclusive : ∀ r, neededForCare r → causesBirth r) :
    ¬ neededForCare sponsor := fun h => outside (exclusive _ h)

/-- III.67.7, ad 2. Aquinas distinguishes the causes of birth from the offices assisting birth and education. He expressly allows a single minister to baptize in an emergency. A case without a sponsor then refutes its absolute necessity for validity. -/
theorem the_role_of_a_sponsor_in_subsequent_nurture_does_not_make_sponsorship_a_condition_of_the_sacrament
    {R : Type}
    (urgent : R)
    (valid hasSponsor : R → Prop)
    (emergency : valid urgent ∧ ¬ hasSponsor urgent) :
    ¬ (∀ r, valid r → hasSponsor r) := fun all => emergency.2 (all _ emergency.1)

/-- III.67.7, arg. 3. The objection gives a physically independent adult. It proposes a restriction of the sponsor’s function to physical assistance, which the reply corrects by specifying a need for spiritual guidance. -/
theorem an_adults_physical_ability_to_leave_the_font_rules_out_the_sponsor_only_if_physical_support_exhausts_the_role
    {P : Type}
    (adult : P)
    (physicallyDependent needsGuidance : P → Prop)
    (selfSupport : ¬ physicallyDependent adult)
    (assumedFunction : ∀ p, needsGuidance p → physicallyDependent p) :
    ¬ needsGuidance adult := fun h => selfSupport (assumedFunction _ h)

/-- III.67.7, ad 3. The sponsor’s charge concerns the new Christian’s formation. The earlier conclusion on regeneration and instruction supplies the need for a guide although the person has no need for help in standing. -/
theorem a_physically_independent_adult_can_still_be_a_beginner_in_the_life_of_faith
    {P : Type}
    (adult : P)
    (newlyRegenerated needsInstruction requiresSponsor physicallyDependent : P → Prop)
    (birth : newlyRegenerated adult)
    (development : ∀ p, newlyRegenerated p → needsInstruction p)
    (care : ∀ p, needsInstruction p → requiresSponsor p)
    (strength : ¬ physicallyDependent adult) :
    requiresSponsor adult ∧ ¬ (∀ p, requiresSponsor p → physicallyDependent p) := by
  have guide := Aquinas.Tertia.spiritual_regeneration_introduces_a_need_for_teaching_after_the_washing P adult newlyRegenerated needsInstruction requiresSponsor birth development care
  exact ⟨guide,fun all => strength (all _ guide)⟩

/-- III.67.7, s. c.. Dionysius describes the priest entrusting the newly baptized person to the sponsor and guide. This witness provides the relation of responsibility after the rite. It does not assign the earlier act of baptizing to the guide. -/
theorem dionysiuss_hand_over_to_a_guide_distinguishes_the_task_of_guidance_from_the_priests_act_of_delivery
    {P : Type}
    (priest guide novice : P)
    (entrusts : P → P → P → Prop)
    (guides : P → P → Prop)
    (dionysius : entrusts priest novice guide)
    (office : ∀ p n g, entrusts p n g → guides g n) :
    guides guide novice := office _ _ _ dionysius

/-- III.67.8, arg. 1. The objection says some sponsors lack special instruction. It assumes that such instruction is indispensable to the task for everyone. The reply varies the qualification with the danger to the child’s formation. -/
theorem admission_of_a_sponsor_without_special_learning_would_disprove_an_obligation_to_instruct_only_if_every_sponsor_needed_this_learning
    {P : Type}
    (sponsor : P)
    (learned owesCare : P → Prop)
    (simple : ¬ learned sponsor)
    (universal : ∀ p, owesCare p → learned p) :
    ¬ owesCare sponsor := fun h => simple (universal _ h)

/-- III.67.8, ad 1. Aquinas reports the Mainz rule about the sponsor and recalls the exceptional case of the baptizing minister. The recipient can therefore receive the sacrament without a sponsor who satisfies the ordinary qualification. The differentiation of roles also explains why the kind of expertise needed depends on the risk of deficient instruction. -/
theorem an_unbaptized_person_can_minister_in_necessity_without_being_eligible_to_serve_as_sponsor
    {P : Type}
    (minister : P)
    (baptized canMinister canSponsor : P → Prop)
    (urgent : canMinister minister ∧ ¬ baptized minister)
    (mainz : ∀ p, canSponsor p → baptized p) :
    canMinister minister ∧ ¬ canSponsor minister := ⟨urgent.1,fun h => urgent.2 (mainz _ h)⟩

/-- III.67.8, arg. 2. Aristotle identifies being, nourishment and discipline as gifts from a father. The objection transfers this ordinary duty to the distinct office of spiritual sponsorship then compares that result with the canonical prohibition. -/
theorem the_fathers_ordinary_role_in_discipline_would_make_him_the_necessary_sponsor_only_if_every_kind_of_instruction_belonged_to_him
    {P : Type}
    (father : P)
    (furnishesFamilyDiscipline shouldSponsor : P → Prop)
    (aristotle : furnishesFamilyDiscipline father)
    (transfer : ∀ p, furnishesFamilyDiscipline p → shouldSponsor p) :
    shouldSponsor father := transfer _ aristotle

/-- III.67.8, ad 2. Hebrews 12 distinguishes the father of spirits and the fathers of the flesh. Aquinas accordingly assigns the educational offices to different persons in the ordinary case and explicitly makes room for necessity. -/
theorem the_ordinary_distinction_between_spiritual_and_natural_parenthood_allows_a_stated_exception_of_necessity
    {C : Type}
    (routine : C)
    (necessary sameParent : C → Prop)
    (ruleOfCare : ∀ c, sameParent c → necessary c)
    (regular : ¬ necessary routine) :
    ¬ sameParent routine := fun h => regular (ruleOfCare _ h)

/-- III.67.8, arg. 3. The objection reasons from the capacity of several to teach more than one to their becoming jointly principal sponsors. Its inference requires a transfer from the activity of assisting to the holding of the governing role. -/
theorem a_greater_number_of_helpers_entails_more_principal_sponsors_only_if_help_and_governing_charge_are_equivalent
    {P : Type}
    (assistant : P)
    (canHelp principalSponsor : P → Prop)
    (capacity : canHelp assistant)
    (equivalence : ∀ p, canHelp p → principalSponsor p) :
    principalSponsor assistant := equivalence _ capacity

/-- III.67.8, ad 3. Aquinas distinguishes one governing teacher from coadjutors. A second instructor helping with the task does not force the role of principal to multiply. This responds to the canonical prescription for one sponsor. -/
theorem one_principal_sponsor_can_direct_formation_while_another_person_genuinely_assists
    {P : Type}
    (guide helper : P)
    (principal assists : P → Prop)
    (office : principal guide)
    (help : assists helper)
    (unique : ∀ x y, principal x → principal y → x = y)
    (distinct : helper ≠ guide) :
    principal guide ∧ assists helper ∧ ¬ principal helper := ⟨office,help,fun h => distinct (unique _ _ h office)⟩

/-- III.67.8, s. c.. The Easter sermon quoted in the canonical tradition calls sponsors sureties. The Master IV.6 c.6 explains the limit of that responsibility when a diligent sponsor and a grown child exercise distinct offices. The Summa further specifies when a sponsor must intervene if parents are no longer supplying instruction. -/
theorem the_sponsors_suretyship_entails_a_real_obligation_of_care_without_making_the_diligent_sponsor_liable_for_every_later_breach
    {P : Type}
    (child sponsor : P)
    (answersFor mustCare diligent owesPledge breaches answerable : P → Prop)
    (sponsorship : answersFor sponsor)
    (duty : ∀ p, answersFor p → mustCare p)
    (effort : diligent sponsor)
    (limit : ∀ p, answersFor p → diligent p → ¬ answerable p)
    (maturity : owesPledge child)
    (failure : breaches child)
    (responsibility : ∀ p, owesPledge p → breaches p → answerable p) :
    (mustCare sponsor ∧ ¬ answerable sponsor) ∧ answerable child ∧ sponsor ≠ child ∧ ¬ (∀ p, mustCare p → answerable p) := Lombard.the_baptismal_pledge_binds_the_grown_child_and_leaves_the_diligent_sponsor_with_a_different_duty child sponsor answersFor mustCare diligent owesPledge breaches answerable sponsorship duty effort limit maturity failure responsibility

end Aquinas.TheActOfTheMinisterAndTheCareOfTheSponsor
