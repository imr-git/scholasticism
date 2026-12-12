import Scholasticism.Aquinas.TheContentAndOrderOfObligationsInTheTwoTables

namespace Aquinas.TheFormOfTheCommandsAndTheLimitsOfDispensation

/-- I-II.100.7, arg. 1. The objection moves from moral opposition to a demand for two explicit formulations in every subject. The logical step requires a rule from the opposition to explicit formulation. -/
theorem having_a_virtue_and_an_opposed_vice_in_each_field_yields_paired_commands_only_under_a_rule_requiring_both_to_be_explicit
    {D : Type}
    (field : D)
    (hasVirtue hasVice positiveForm negativeForm : D → Prop)
    (opposition : hasVirtue field ∧ hasVice field)
    (demand : ∀ d, hasVirtue d → hasVice d → positiveForm d ∧ negativeForm d) :
    positiveForm field ∧ negativeForm field := demand field opposition.1 opposition.2

/-- I-II.100.7, ad 1. Aquinas uses two opposed colors with a third possible subject to distinguish contrary from contradictory predicates. He applies this asymmetry to avoiding injury to everyone and returning a particular benefit to a creditor. -/
theorem the_exclusion_of_black_by_white_does_not_make_every_nonblack_thing_white_and_the_same_asymmetry_limits_the_inference_from_noninjury_to_a_positive_benefit
    {C P : Type}
    (thirdColor : C)
    (stranger : P)
    (white black : C → Prop)
    (avoidsInjury owesBenefit : P → Prop)
    (colors : ¬ black thirdColor ∧ ¬ white thirdColor)
    (opposites : ∀ c, white c → ¬ black c)
    (neighbor : avoidsInjury stranger ∧ ¬ owesBenefit stranger) :
    (∀ c, white c → ¬ black c) ∧ ¬ (∀ c, ¬ black c → white c) ∧ ¬ (∀ p, avoidsInjury p → owesBenefit p) := ⟨opposites,fun all => colors.2 (all thirdColor colors.1),fun all => neighbor.2 (all stranger neighbor.1)⟩

/-- I-II.100.7, arg. 2. The objection moves from the existence of a reason for every law to the statement of that reason in its words. -/
theorem isidores_requirement_of_a_reason_for_law_requires_a_reason_to_be_printed_in_every_precept_only_if_a_reason_must_always_be_expressed
    {P : Type}
    (precept : P)
    (law rational express : P → Prop)
    (included : law precept)
    (isidore : ∀ p, law p → rational p)
    (transfer : ∀ p, rational p → express p) :
    express precept := transfer precept (isidore precept included)

/-- I-II.100.7, ad 2. The reasons for a prohibition on cult images and for an appointed day explain determinations of general moral duties. An evident moral command can remain rational when its text leaves that reason unstated. -/
theorem a_reason_can_go_unstated_for_a_manifest_moral_duty_while_an_added_ceremonial_determination_calls_for_an_explanation
    {P : Type}
    (evidentDuty sabbath images : P)
    (hasReason statedReason extraDetermination : P → Prop)
    (manifest : hasReason evidentDuty ∧ ¬ statedReason evidentDuty)
    (cases : extraDetermination sabbath ∧ extraDetermination images)
    (teaching : ∀ p, extraDetermination p → statedReason p) :
    (statedReason sabbath ∧ statedReason images) ∧ ¬ (∀ p, hasReason p → statedReason p) := ⟨⟨teaching sabbath cases.1,teaching images cases.2⟩,fun all => manifest.2 (all evidentDuty manifest.1)⟩

/-- I-II.100.7, arg. 3. The objection asks why rewards merited by observing all commands are expressly promised only in two. Leonine VII p. 213 and the Corpus name the first and fourth, while the Dominican text names the second and fourth. The proof compares the enumerations and tests the all-precepts inference on the Latin text. -/
theorem the_latin_and_dominican_wordings_agree_on_the_fourth_command_and_distinguish_which_other_command_the_objection_names_for_a_promise
    {P : Type}
    (first second fourth : P)
    (latinMarked englishMarked rewardable : P → Prop)
    (distinct : first ≠ second ∧ first ≠ fourth ∧ second ≠ fourth)
    (latin : ∀ p, latinMarked p ↔ p = first ∨ p = fourth)
    (english : ∀ p, englishMarked p ↔ p = second ∨ p = fourth)
    (observance : rewardable second) :
    (latinMarked fourth ∧ englishMarked fourth) ∧ (latinMarked first ∧ ¬ englishMarked first) ∧ (englishMarked second ∧ ¬ latinMarked second) ∧ ¬ (∀ p, rewardable p → latinMarked p) := by
  have nf : ¬ englishMarked first := fun h => ((english first).1 h).elim distinct.1 distinct.2.1
  have ns : ¬ latinMarked second := fun h => ((latin second).1 h).elim (fun e => distinct.1 e.symm) distinct.2.2
  exact ⟨⟨(latin fourth).2 (Or.inr rfl),(english fourth).2 (Or.inr rfl)⟩,⟨(latin first).2 (Or.inl rfl),nf⟩,⟨(english second).2 (Or.inl rfl),ns⟩,fun all => ns (all second observance)⟩

/-- I-II.100.7, ad 3. The reply identifies two appearances of diminished benefit. The first concerns a failure of expected repayment. The second concerns an advantage the worshipper believes an illicit pact would yield. The explanation takes the appearance as a motive without asserting its truth. -/
theorem the_lack_of_an_expected_return_from_aging_parents_and_the_loss_of_an_imagined_advantage_from_idols_explain_two_explicit_promises
    {P : Type}
    (honor renounceIdols : P)
    (noExpectedReturn forgoneApparentGain seemsCostly promise : P → Prop)
    (parents : noExpectedReturn honor)
    (idols : forgoneApparentGain renounceIdols)
    (one : ∀ p, noExpectedReturn p → seemsCostly p)
    (another : ∀ p, forgoneApparentGain p → seemsCostly p)
    (inducement : ∀ p, seemsCostly p → promise p) :
    promise honor ∧ promise renounceIdols := ⟨inducement honor (one honor parents),inducement renounceIdols (another renounceIdols idols)⟩

/-- I-II.100.7, arg. 4. The objection transfers a general description of the old dispensation to each of its sentences. -/
theorem the_general_description_of_the_old_law_as_a_law_of_fear_entails_a_threat_in_each_clause_only_if_the_wholes_character_is_distributed
    {P : Type}
    (command : P)
    (inOldLaw explicitThreat : P → Prop)
    (usesFear : Prop)
    (memberOfLaw : inOldLaw command)
    (regime : usesFear)
    (distributes : ∀ p, inOldLaw p → usesFear → explicitThreat p) :
    explicitThreat command := distributes command memberOfLaw regime

/-- I-II.100.7, ad 4. Aquinas cites the Ethics on using punishment where vice finds an established disposition. In his account custom explains one risk, repeated occasion the other. -/
theorem the_customary_practice_of_idolatry_and_the_frequency_of_oaths_supply_different_reasons_for_a_threat_in_the_first_two_commands
    {F : Type}
    (idolatry perjury : F)
    (customary frequentlyOccasioned prone threat : F → Prop)
    (custom : customary idolatry)
    (oaths : frequentlyOccasioned perjury)
    (habit : ∀ f, customary f → prone f)
    (occasion : ∀ f, frequentlyOccasioned f → prone f)
    (sanction : ∀ f, prone f → threat f) :
    threat idolatry ∧ threat perjury := ⟨sanction idolatry (habit idolatry custom),sanction perjury (occasion perjury oaths)⟩

/-- I-II.100.7, arg. 5. Proverbs 3:3 gives the injunction about the tablets of the heart. The objection adds the transfer from general obligation to an explicit mention of memory. -/
theorem the_duty_to_remember_every_command_entails_an_explicit_reminder_in_every_command_only_if_retention_requires_a_textual_signal
    {P : Type}
    (word : P)
    (divine mustRemember mentionsMemory : P → Prop)
    (command : divine word)
    (proverb : ∀ p, divine p → mustRemember p)
    (transfer : ∀ p, mustRemember p → mentionsMemory p) :
    mentionsMemory word := transfer word (proverb word command)

/-- I-II.100.7, ad 5. Aquinas gives alternative explanations of the Sabbath’s explicit reminder. One concerns what the observance commemorates and the other the determination of the day beyond natural law. -/
theorem commemoration_of_creation_and_an_appointed_day_provide_independent_reasons_for_the_sabbath_reminder
    {P : Type}
    (sabbath : P)
    (commemoratesPast determinedDay callsForReminder : P → Prop)
    (creation : commemoratesPast sabbath)
    (appointment : determinedDay sabbath)
    (memory : ∀ p, commemoratesPast p → callsForReminder p)
    (instruction : ∀ p, determinedDay p → callsForReminder p) :
    (commemoratesPast sabbath ∧ determinedDay sabbath ∧ callsForReminder sabbath) ∧ (∀ p, commemoratesPast p ∨ determinedDay p → callsForReminder p) := ⟨⟨creation,appointment,memory sabbath creation⟩,fun p h => h.elim (memory p) (instruction p)⟩

/-- I-II.100.7, s. c.. Wisdom 11 supplies number, weight and measure in created works. Aquinas uses an argument from the lesser to the greater about the promulgation of divine law. -/
theorem the_appeal_from_measure_in_creation_to_fitness_of_instruction_requires_an_analogy_between_the_two_divine_works
    {W : Type}
    (creation teaching : W)
    (measured fitting : W → Prop)
    (stronger : W → W → Prop)
    (wisdom : measured creation)
    (comparison : stronger teaching creation)
    (inference : ∀ x y, stronger x y → measured y → fitting x) :
    fitting teaching := inference teaching creation comparison wisdom

/-- I-II.100.8, arg. 1. The objection invokes Aristotle on changeable natural justice. The location of the failure in some natural rule alone leaves the identification of that rule with a Ten Word open. -/
theorem a_failing_particular_application_of_natural_justice_supports_dispensability_of_a_decalogue_precept_only_if_the_failing_rule_is_one_of_its_principles
    {P : Type}
    (rule : P)
    (natural fails dispensable inTen : P → Prop)
    (aristotle : natural rule ∧ fails rule)
    (exceptionRule : ∀ p, fails p → dispensable p)
    (transfer : ∀ p, natural p → fails p → inTen p) :
    ∃ p, inTen p ∧ dispensable p := ⟨rule,transfer rule aristotle.1 aristotle.2,exceptionRule rule aristotle.2⟩

/-- I-II.100.8, ad 1. The reply distinguishes the relation of justice itself and a determinate way of observing it. The failing instance defeats transfer of exceptionlessness to all such ways. -/
theorem variable_modes_of_doing_justice_and_the_unfailing_obligation_of_justice_cannot_be_identified
    {P : Type}
    (justice mode : P)
    (holdsInAll failsSometimes : P → Prop)
    (principle : holdsInAll justice)
    (application : failsSometimes mode)
    (incompatibility : ∀ p, holdsInAll p → ¬ failsSometimes p) :
    justice ≠ mode ∧ ¬ holdsInAll mode ∧ ¬ (∀ p, failsSometimes p → p = justice) := by
  have h := incompatibility justice principle
  exact ⟨fun e => h (e.symm ▸ application),fun all => incompatibility mode all application,fun all => h ((all mode application) ▸ application)⟩

/-- I-II.100.8, arg. 2. The objection moves from human lawgiving to the divine lawgiver and then from God to a prelate. The second transfer requires authority over the specific matter at issue. -/
theorem the_appeal_to_pauls_acting_in_the_person_of_christ_requires_plenary_delegation_to_extend_an_analogy_of_lawgivers_to_every_precept
    {P R : Type}
    (god prelate : P)
    (rule : R)
    (canExcept entrusted : P → R → Prop)
    (analogy : canExcept god rule)
    (represents : entrusted prelate rule)
    (delegation : ∀ p r, entrusted p r → canExcept god r → canExcept p r) :
    canExcept prelate rule := delegation prelate rule represents analogy

/-- I-II.100.8, ad 2. Second Timothy 2:13 supplies divine consistency. Aquinas adds the metaphysical identity of God with justice to infer that abolishing the order of justice could never be a divine permission. -/
theorem divine_fidelity_and_the_identification_of_god_with_justice_exclude_a_permission_abolishing_its_order
    {D : Type}
    (abolishesJustice deniesSelf possibleDivineAct : D → Prop)
    (identityPremise : ∀ d, abolishesJustice d → deniesSelf d)
    (fidelity : ∀ d, possibleDivineAct d → ¬ deniesSelf d) :
    ∀ d, possibleDivineAct d → ¬ abolishesJustice d := fun d h a => fidelity d h (identityPremise d a)

/-- I-II.100.8, arg. 3. The objection treats an authorized case under human law as an exception to a prohibition. It must assume the morally specified offense is instantiated in that case. -/
theorem an_authorized_case_counts_as_a_dispensation_from_a_prohibition_only_if_the_prohibition_includes_that_case_under_its_moral_description
    {C : Type}
    (caseAtIssue : C)
    (authorized prohibitedUnderSameDescription exceptionToPrecept : C → Prop)
    (legalPremise : authorized caseAtIssue)
    (broadReading : prohibitedUnderSameDescription caseAtIssue)
    (inference : ∀ c, authorized c → prohibitedUnderSameDescription c → exceptionToPrecept c) :
    exceptionToPrecept caseAtIssue := inference caseAtIssue legalPremise broadReading

/-- I-II.100.8, ad 3. The proof takes the respective narrative claims about what is owed and which marriage was established, then tests whether theft or adultery follows under Aquinas’s account. It leaves the special divine authorities of the scriptural examples as attributed premises. -/
theorem the_exodus_and_hosea_examples_change_the_due_relation_needed_for_the_description_of_the_fault_while_preserving_the_prohibition_of_injustice
    {C : Type}
    (exodus hosea : C)
    (dueTransfer marriageEstablished theft adultery : C → Prop)
    (judgment : dueTransfer exodus)
    (marriage : marriageEstablished hosea)
    (property : ∀ c, theft c → ¬ dueTransfer c)
    (fidelity : ∀ c, adultery c → ¬ marriageEstablished c) :
    ¬ theft exodus ∧ ¬ adultery hosea ∧ ¬ (∀ c, dueTransfer c → theft c) := by
  have n := fun h => property exodus h judgment
  exact ⟨n,fun h => fidelity hosea h marriage,fun all => n (all exodus judgment)⟩

/-- I-II.100.8, arg. 4. The objector presents a scriptural case as an exception. The inference rests on a prior interpretation of the scope of the Sabbath rule. -/
theorem the_maccabean_case_would_be_a_dispensation_only_if_an_act_required_to_preserve_life_fell_under_the_sabbath_prohibition
    {C : Type}
    (sabbathCase : C)
    (authorized fallsUnderProhibition dispensed : C → Prop)
    (maccabees : authorized sabbathCase)
    (literalReading : fallsUnderProhibition sabbathCase)
    (transfer : ∀ c, authorized c → fallsUnderProhibition c → dispensed c) :
    dispensed sabbathCase := transfer sabbathCase maccabees literalReading

/-- I-II.100.8, ad 4. The reply compares 1 Maccabees 2 with the Gospel reading of the Sabbath in Matthew 12. Aquinas calls this interpretation: the work is outside what constitutes a violation. -/
theorem reading_the_sabbath_precept_in_light_of_human_welfare_can_exclude_a_necessary_work_from_its_scope_without_suspending_the_rule
    {C : Type}
    (necessaryCase : C)
    (neededForLife violatesSabbath waived : C → Prop)
    (ruleValid : Prop)
    (caseDatum : neededForLife necessaryCase)
    (gospel : ∀ c, neededForLife c → ¬ violatesSabbath c)
    (waiver : ∀ c, waived c → violatesSabbath c)
    (validity : ruleValid) :
    (¬ violatesSabbath necessaryCase ∧ ruleValid) ∧ ¬ waived necessaryCase := by
  have n := gospel necessaryCase caseDatum
  exact ⟨⟨n,validity⟩,fun h => n (waiver necessaryCase h)⟩

/-- I-II.100.8, s. c.. The counterauthority applies the censure in Isaiah 24:5 to the Ten Words as covenantal essentials. The obligation follows here under that reading of the referent. -/
theorem isaiahs_censure_of_breaking_the_everlasting_covenant_supplies_a_judgment_against_treating_its_essential_order_as_waivable
    {C : Type}
    (removal : C)
    (breaksCovenant reproved legitimate : C → Prop)
    (reading : breaksCovenant removal)
    (isaiah : ∀ c, breaksCovenant c → reproved c)
    (incompatibility : ∀ c, reproved c → ¬ legitimate c) :
    reproved removal ∧ ¬ legitimate removal := ⟨isaiah removal reading,incompatibility removal (isaiah removal reading)⟩

/-- I-II.100.8, co.. Aquinas contrasts a special mode whose omission can advance the common good with destroying the very order of justice. The earlier result excluding a derogation from justice composes with the permitted particular case. -/
theorem a_permission_preserving_the_laws_end_and_a_permission_destroying_justice_have_different_claims_to_dispensation
    {C : Type}
    (special destructive : C)
    (contradicts serves permissible dispensable : C → Prop)
    (purpose : serves special)
    (authorization : permissible special)
    (particular : ∀ c, serves c → permissible c → dispensable c)
    (opposition : contradicts destructive)
    (incompatible : ∀ c, contradicts c → ¬ serves c)
    (endOfLaw : ∀ c, dispensable c → serves c) :
    (dispensable special ∧ ¬ dispensable destructive) ∧ special ≠ destructive := by
  have yes := particular special purpose authorization
  have no := Aquinas.MoralDecalogue.dispensation_cannot_set_aside_the_order_of_justice_as_such contradicts serves dispensable destructive opposition incompatible endOfLaw
  exact ⟨⟨yes,no⟩,fun e => no (e ▸ yes)⟩

end Aquinas.TheFormOfTheCommandsAndTheLimitsOfDispensation
