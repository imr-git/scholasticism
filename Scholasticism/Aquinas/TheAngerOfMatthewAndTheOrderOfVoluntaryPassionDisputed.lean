import Scholasticism.Aquinas.EquityRestraintAndTheMotivesForRelievingHarmDisputed

namespace Aquinas.TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed

/-- II-II.158.1, arg. 1. The objection quotes Jerome on two readings of Matthew 5:22. Every instance falling under anger without cause also falls under anger, whereas a case of anger with cause separates the wider predicate from the restricted one. The word anger still requires interpretation. -/
theorem omitting_without_cause_removes_a_condition_from_the_matthean_prohibition
    {A : Type}
    (anger hasCause : A → Prop)
    (witness : A)
    (movement : anger witness)
    (reason : hasCause witness) :
    (∀ a, anger a ∧ ¬ hasCause a → anger a) ∧ ¬ (∀ a, anger a → anger a ∧ ¬ hasCause a) := ⟨fun _ h => h.1,fun h => (h witness movement).2 reason⟩

/-- II-II.158.1, arg. 2. The objection groups remarks by Dionysius, Aristotle, Gregory and Cassian. The earlier treatise explains how disturbance can impede free judgment indirectly through the sensory powers on which judgment draws. A further premise is needed to extend that description to every case of anger. -/
theorem a_disturbance_of_judgment_can_explain_cassians_warning_without_a_universal_claim_about_every_anger
    {P : Type}
    (disturbed impedes judgesFreely : P → Prop)
    (agent : P)
    (passion : disturbed agent)
    (mediation : ∀ p, disturbed p → impedes p)
    (support : ∀ p, judgesFreely p → ¬ impedes p) :
    ¬ judgesFreely agent := Aquinas.MoralAngerEffects.anger_can_disturb_judgment_indirectly disturbed impedes judgesFreely agent passion mediation support

/-- II-II.158.1, arg. 3. The objection links Leviticus on resentment with Deuteronomy on divine judgment. The earlier dispute identifies the additional premise that every human claim to judge usurps what belongs to God. -/
theorem the_exclusive_reading_of_divine_judgment_in_deuteronomy_repeats_the_earlier_objection_about_authority
    {A : Type}
    (humanJudgment usurps wrongful : A → Prop)
    (exclusivity : ∀ a, humanJudgment a → usurps a)
    (divinePrerogative : ∀ a, usurps a → wrongful a) :
    ∀ a, humanJudgment a → wrongful a := Aquinas.ThePurposeOfRedressAndTheLimitsOfAuthorityDisputed.the_objection_from_deuteronomy_requires_every_human_claim_of_judgment_to_usurp_a_divine_prerogative humanJudgment usurps wrongful exclusivity divinePrerogative

/-- II-II.158.1, arg. 4. The objection appeals to Wisdom 12. Sharing the good that one seeks can coexist with a difference in how it is sought. This separates resemblance in end from identity in mode. -/
theorem divine_tranquillity_excludes_every_human_sensitive_movement_only_if_likeness_requires_the_same_mode
    {P G M : Type}
    (good : P → G)
    (mode : P → M)
    (human god : P)
    (intention : good human = good god)
    (difference : mode human ≠ mode god) :
    ¬ (∀ a b, good a = good b → mode a = mode b) := fun h => difference (h human god intention)

/-- II-II.158.1, s. c.. The contrary cites the homily transmitted under Chrysostom’s name. A reason-governed response that satisfies the broad sense of anger is enough for its existential conclusion. The Dominican edition identifies the homily as the Opus imperfectum. -/
theorem a_case_of_reason_governed_zeal_defeats_the_claim_that_every_movement_called_anger_is_vicious
    {A : Type}
    (anger regulated vicious : A → Prop)
    (zeal : A)
    (movement : anger zeal)
    (cause : regulated zeal)
    (defect : ∀ a, vicious a → ¬ regulated a) :
    ∃ a, anger a ∧ ¬ vicious a := Aquinas.AngerAndItsMeasure.anger_as_a_passion_can_be_governed_by_reason anger regulated vicious zeal movement cause defect

/-- II-II.158.1, ad 1. Aquinas applies the Stoic and Peripatetic distinction from the first part of the second part. Jerome’s reading concerns resentment directed at harming the neighbor. A rationally ordered sensitive movement satisfies the broader description and falls outside the narrow one. -/
theorem jeromes_prohibition_can_cover_the_narrow_sense_while_a_regulated_movement_satisfies_the_broader_sense
    {A : Type}
    (sensitive regulated broad narrow : A → Prop)
    (zeal : A)
    (movement : sensitive zeal)
    (measure : regulated zeal)
    (aristotle : ∀ a, sensitive a → broad a)
    (stoic : ∀ a, narrow a → ¬ regulated a) :
    broad zeal ∧ ¬ narrow zeal := Aquinas.MoralMeasuredPassion.two_senses_of_passion sensitive regulated broad narrow zeal movement measure aristotle stoic

/-- II-II.158.1, ad 2. Aquinas compares an artisan who has already deliberated and is carrying out the work. Gregory’s distinction between disturbance and blindness allows a sound earlier judgment to survive a later interruption of further deliberation. -/
theorem interruption_of_further_deliberation_during_execution_need_not_undo_the_reasoned_choice
    {A : Type}
    (executing stillDeliberates soundJudgment : A → Prop)
    (craft : A)
    (exercise : executing craft)
    (interruption : ¬ stillDeliberates craft)
    (retained : soundJudgment craft) :
    ∃ a, executing a ∧ ¬ stillDeliberates a ∧ soundJudgment a := ⟨craft,exercise,interruption,retained⟩

/-- II-II.158.1, ad 3. Aquinas distinguishes wishing someone harm as an end from concern for correction and justice, and cites Romans 13 concerning public authority. The result uses the earlier account of an intention opposed to charity. It supplies no individual permission to punish. -/
theorem wishing_the_neighbors_suffering_for_its_own_sake_is_excluded_by_the_earlier_rule_of_charity
    {A : Type}
    (restsInHarm contraryToCharity permissible : A → Prop)
    (intention : A)
    (endOfChoice : restsInHarm intention)
    (hatred : ∀ a, restsInHarm a → contraryToCharity a)
    (limit : ∀ a, permissible a → ¬ contraryToCharity a) :
    ¬ permissible intention := Aquinas.RedressAndIntention.making_anothers_suffering_the_end_of_redress_conflicts_with_charity restsInHarm contraryToCharity permissible intention endOfChoice hatred limit

/-- II-II.158.1, ad 4. Aquinas grounds likeness in the good desired and distinguishes divine and human modes of willing. From the historical theological premise that God lacks sensitive appetite and the human response involves it, the modes differ. -/
theorem the_divine_and_human_desire_for_good_can_share_an_end_while_only_the_human_mode_involves_sensitive_appetite
    {P G M : Type}
    (goal : P → G)
    (mode : P → M)
    (sensitive : M → Prop)
    (god human : P)
    (likeness : goal human = goal god)
    (movement : sensitive (mode human))
    (simplicity : ¬ sensitive (mode god)) :
    goal human = goal god ∧ mode human ≠ mode god := ⟨likeness,fun h => simplicity (h ▸ movement)⟩

/-- II-II.158.2, arg. 1. The objection uses the Ethics on the absence of praise or blame for simply being moved. Its conclusion follows when that statement is read as applying to every particular manner in which anger occurs. -/
theorem treating_every_passion_as_morally_unassessable_would_exclude_anger_only_on_an_unqualified_reading_of_aristotle
    {A : Type}
    (anger passion morallyAssessable sin : A → Prop)
    (classification : ∀ a, anger a → passion a)
    (reading : ∀ a, passion a → ¬ morallyAssessable a)
    (blame : ∀ a, sin a → morallyAssessable a) :
    ∀ a, anger a → ¬ sin a := fun a h guilty => reading a (classification a h) (blame a guilty)

/-- II-II.158.2, arg. 2. The objector sees only a neighbor’s harm. The earlier psychology distinguishes what is sought under an appearance of good from what is resented as harmful. A motive can have both descriptions in their respective objects. -/
theorem an_apparent_good_of_redress_is_compatible_with_resentment_of_an_injury
    {G : Type}
    (soughtAsGood resented : G → Prop)
    (redress wrongdoer : G)
    (purelyHarm : G → Prop)
    (remedy : soughtAsGood redress)
    (injury : resented wrongdoer)
    (qualification : ∀ g, soughtAsGood g → ¬ purelyHarm g) :
    ¬ purelyHarm redress ∧ resented wrongdoer := Aquinas.MoralAnger.anger_has_two_aspects_of_object soughtAsGood resented redress wrongdoer purelyHarm remedy injury qualification

/-- II-II.158.2, arg. 3. The objector appeals to a gloss on the Psalm and to Aristotle on acting with sorrow. The inference from sorrow about the injury to sorrow about one’s angry response shifts the object. One case with the former and without the latter exposes that shift. -/
theorem a_persons_grief_over_a_perceived_injury_does_not_show_that_the_subsequent_anger_itself_is_unwilled
    {P E : Type}
    (grieves : P → E → Prop)
    (person : P)
    (injury response : E)
    (pain : grieves person injury)
    (distinction : ¬ grieves person response) :
    injury ≠ response := fun h => distinction (h ▸ pain)

/-- II-II.158.2, arg. 4. Damascene on sin and nature and Jerome on anger’s humanity ground the objection. A movement arising from a natural faculty may still fail the standard for the exercise of the faculty. -/
theorem the_natural_power_to_be_angry_and_the_moral_measure_of_its_exercise_are_different_questions
    {A : Type}
    (fromNaturalPower measured entirelyOrdered : A → Prop)
    (excessive : A)
    (faculty : fromNaturalPower excessive)
    (manner : ¬ measured excessive)
    (standard : ∀ a, entirelyOrdered a → measured a) :
    ¬ (∀ a, fromNaturalPower a → entirelyOrdered a) := fun h => manner (standard excessive (h excessive faculty))

/-- II-II.158.2, s. c.. The contrary invokes Ephesians 4. The reply takes the rebuked anger to be disordered. The coexistence of a rebuked instance and a regulated one defeats an inference from the rebuke to every instance of the broader term. -/
theorem pauls_instruction_to_put_away_anger_and_the_psalms_qualification_require_a_distinction_of_scope
    {A : Type}
    (anger censured : A → Prop)
    (fault zeal : A)
    (pauline : anger fault ∧ censured fault)
    (regulated : anger zeal ∧ ¬ censured zeal) :
    (∃ a, anger a ∧ censured a) ∧ ¬ (∀ a, anger a → censured a) := ⟨⟨fault,pauline⟩,fun h => regulated.2 (h zeal regulated.1)⟩

/-- II-II.158.2, ad 1. The reply says the passion taken simply does not settle its merit, demerit, praise or blame. The earlier theory explains how permitting or commanding a particular manner of movement makes it voluntary and morally assessable. -/
theorem voluntary_permission_or_command_can_bring_a_particular_anger_under_moral_appraisal
    {A : Type}
    (commanded permitted voluntary assessable : A → Prop)
    (episode : A)
    (control : commanded episode ∨ permitted episode)
    (active : ∀ a, commanded a → voluntary a)
    (permissive : ∀ a, permitted a → voluntary a)
    (norm : ∀ a, voluntary a → assessable a) :
    assessable episode := Aquinas.MoralMeasuredPassion.passions_evaluated_through_voluntariness commanded permitted voluntary assessable episode control active permissive norm

/-- II-II.158.2, ad 2. Aquinas describes the object as an apparent good of redress. Its attractiveness explains turning toward it, while the object’s merely apparent value leaves open moral fault. -/
theorem an_anticipated_redress_can_attract_appetite_as_a_changeable_apparent_good_even_when_wrongly_sought
    {G : Type}
    (appearsGood attracts changeable : G → Prop)
    (redress : G)
    (appearance : appearsGood redress)
    (temporal : changeable redress)
    (appetite : ∀ g, appearsGood g → attracts g) :
    ∃ g, changeable g ∧ attracts g := ⟨redress,temporal,appetite redress appearance⟩

theorem distinguishing_a_separate_opportunity_to_check_each_movement_from_preventing_every_movement_together_reuses_the_earlier_quantifier_example :
    (∀ event : Bool, ∃ course : Bool, course = event) ∧
    ¬ (∃ course : Bool, ∀ event : Bool, course = event) :=
  Aquinas.MoralNeedForGrace.particular_avoidability_is_not_joint_avoidability

/-- II-II.158.2, ad 4. The reply locates the human standard in the order of an irascible faculty to reason. A movement of that natural faculty contrary to reason falls outside the human standard in the specified respect. -/
theorem a_natural_faculty_can_have_an_exercise_that_fails_the_human_standard_of_reason
    {A : Type}
    (fromFaculty followsReason naturalInHumanMode : A → Prop)
    (episode : A)
    (origin : fromFaculty episode)
    (disorder : ¬ followsReason episode)
    (account : ∀ a, naturalInHumanMode a → followsReason a) :
    fromFaculty episode ∧ ¬ naturalInHumanMode episode := ⟨origin,fun h => disorder (account episode h)⟩

end Aquinas.TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed
