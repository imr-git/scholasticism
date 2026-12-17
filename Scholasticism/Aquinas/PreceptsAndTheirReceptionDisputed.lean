import Scholasticism.Aquinas.ExerciseOfIntellectDisputed
import Scholasticism.Aquinas.FaithPrecepts

namespace Aquinas.PreceptsAndTheirReceptionDisputed

/-- II-II.16.1, arg. 1. Hebrews 11 says that pleasing God requires faith. The objection reasons from this necessity to the need for an express precept. -/
theorem the_argument_from_hebrews_needs_a_principle_that_necessary_conditions_receive_express_commands
    {A : Type}
    (pleasesGod believes : A → Prop)
    (requiresExpressPrecept : (A → Prop) → Prop)
    (hebrews : ∀ a, pleasesGod a → believes a)
    (legislativePremise : ∀ p, (∀ a, pleasesGod a → p a) → requiresExpressPrecept p) :
    requiresExpressPrecept believes := legislativePremise believes hebrews

/-- II-II.16.1, arg. 2. The objection cites John 14 and the claim that the New Testament is contained in figure in the Old. -/
theorem typological_inclusion_implies_an_earlier_express_command_only_under_an_extra_assumption_about_expression
    {C : Type}
    (explicitInNew figuredInOld explicitInOld : C → Prop)
    (commandOfBelief : C)
    (john : explicitInNew commandOfBelief)
    (typology : ∀ c, explicitInNew c → figuredInOld c)
    (expressness : ∀ c, figuredInOld c → explicitInOld c) :
    explicitInOld commandOfBelief := expressness commandOfBelief (typology commandOfBelief john)

/-- II-II.16.1, arg. 3. Exodus 20 prohibits other gods, and Deuteronomy 13 forbids listening to a prophet who would draw people away. The objection invokes parity with commanding the corresponding virtue. -/
theorem a_prohibition_of_an_opposite_yields_an_express_positive_precept_only_under_the_objectors_parity
    {A : Type}
    (prohibited commanded : A → Prop)
    (opposite : A → A)
    (foreignWorship faith : A)
    (exodus : prohibited foreignWorship)
    (correspondence : opposite foreignWorship = faith)
    (parity : ∀ a, prohibited a → commanded (opposite a)) :
    commanded faith := correspondence ▸ parity foreignWorship exodus

/-- II-II.16.1, arg. 4. The objection appeals to Exodus 12, where parents must explain the Passover observance to their children. The selected inference concerns confession and teaching. -/
theorem the_passover_instruction_exhibits_an_express_command_regarding_an_outward_act_of_faith
    {A : Type}
    (commanded explainsPassover outwardProfession : A → Prop)
    (instruction : A)
    (exodus : commanded instruction ∧ explainsPassover instruction)
    (confession : ∀ a, explainsPassover a → outwardProfession a) :
    ∃ a, commanded a ∧ outwardProfession a := ⟨instruction, exodus.1, confession instruction exodus.2⟩

/-- II-II.16.1, arg. 5. The appeal to a Psalm as law in John 15 motivates the objection’s broad scope for law. Its example is Sirach 2, which directs those who fear the Lord to trust him. -/
theorem a_broad_use_of_law_places_the_exhortation_in_sirach_within_the_law
    {B : Type}
    (oldTestament underBroadLaw containsExhortationToTrust : B → Prop)
    (sirach : B)
    (canon : oldTestament sirach)
    (usage : ∀ b, oldTestament b → underBroadLaw b)
    (passage : containsExhortationToTrust sirach) :
    ∃ b, underBroadLaw b ∧ containsExhortationToTrust b := ⟨sirach, usage sirach canon, passage⟩

/-- II-II.16.1, s. c.. Aquinas cites Romans 3. The objection on the other side of the question treats designation as law of works as excluding the other classification. -/
theorem pauls_distinction_between_works_and_faith_excludes_an_express_precept_only_on_an_exclusive_reading
    {L : Type}
    (lawOfWorks lawOfFaith givesExpressFaithPrecept : L → Prop)
    (oldLaw : L)
    (romans : lawOfWorks oldLaw)
    (contrastOfLaws : ∀ l, lawOfWorks l → ¬ lawOfFaith l)
    (proposedClassification : ∀ l, givesExpressFaithPrecept l → lawOfFaith l) :
    ¬ givesExpressFaithPrecept oldLaw := fun h => contrastOfLaws oldLaw romans (proposedClassification oldLaw h)

/-- II-II.16.1, ad 1. Faith as a beginning of spiritual life supplies the priority appealed to in the reply to the objection from Hebrews. -/
theorem the_necessity_of_a_beginning_explains_why_it_is_presupposed_in_receiving_the_law
    {P : Type}
    (receivesDivineLaw subjectToGod recognizesGod : P → Prop)
    (hearer : P)
    (reception : receivesDivineLaw hearer)
    (legislation : ∀ p, receivesDivineLaw p → subjectToGod p)
    (beginning : ∀ p, subjectToGod p → recognizesGod p) :
    recognizesGod hearer := Aquinas.FaithPrecepts.receiving_divine_law_presupposes_some_recognition_of_its_lawgiver receivesDivineLaw subjectToGod recognizesGod hearer reception legislation beginning

/-- II-II.16.1, ad 2. Aquinas reads John 14 as presupposing belief in God and expressly commanding belief in Christ, an explication concerning the Incarnation. -/
theorem johns_two_clauses_support_a_presupposed_belief_and_a_further_christological_command
    {C : Type}
    (presupposed newlyCommanded : C → Prop)
    (oneGod incarnate : C)
    (firstClause : presupposed oneGod)
    (secondClause : newlyCommanded incarnate)
    (contentDistinction : oneGod ≠ incarnate) :
    ∃ x y, presupposed x ∧ newlyCommanded y ∧ x ≠ y := ⟨oneGod, incarnate, firstClause, secondClause, contentDistinction⟩

/-- II-II.16.1, ad 3. On Aquinas’s account of the earlier law, particulars that could corrupt faith in the one God are proper objects of prohibition. -/
theorem a_prohibition_can_protect_an_already_presupposed_faith_against_a_particular_defect
    {A : Type}
    (threatensFaith prohibited : A → Prop)
    (idolatry : A)
    (monotheismPresupposed : Prop)
    (presupposition : monotheismPresupposed)
    (defect : threatensFaith idolatry)
    (protection : monotheismPresupposed → ∀ a, threatensFaith a → prohibited a) :
    ∃ a, threatensFaith a ∧ prohibited a := ⟨idolatry, defect, protection presupposition idolatry defect⟩

/-- II-II.16.1, ad 4. The reply distinguishes commands about teaching and public profession from the faith through which the person acknowledges the lawgiver. -/
theorem teaching_or_confessing_the_faith_already_presupposes_a_believing_subject
    {P : Type}
    (teachesFaith confessesFaith actsAsBeliever acknowledgesGod : P → Prop)
    (teaching : ∀ p, teachesFaith p → actsAsBeliever p)
    (confession : ∀ p, confessesFaith p → actsAsBeliever p)
    (faith : ∀ p, actsAsBeliever p → acknowledgesGod p) :
    ∀ p, teachesFaith p ∨ confessesFaith p → acknowledgesGod p := fun p h => faith p (h.elim (teaching p) (confession p))

/-- II-II.16.1, ad 5. The addressees fear God and therefore already believe that God is. The additional instruction concerns trust in particular promises. -/
theorem the_addressees_of_sirach_can_already_believe_while_being_exhorted_to_trust_a_promise
    {P : Type}
    (fearsGod believesGodExists urgedToTrustPromise : P → Prop)
    (hearer : P)
    (openingAddress : fearsGod hearer)
    (presupposition : ∀ p, fearsGod p → believesGodExists p)
    (ensuingExhortation : urgedToTrustPromise hearer) :
    ∃ p, believesGodExists p ∧ urgedToTrustPromise p := ⟨hearer, presupposition hearer openingAddress, ensuingExhortation⟩

/-- II-II.16.2, arg. 1. The objection connects the priority of knowledge in directing action to the place at which instructions on knowledge should occur within the law. -/
theorem an_order_of_practical_dependence_gives_an_order_of_precepts_only_if_the_two_orders_agree
    {A : Type}
    (directs precedesInLife precedesInCode : A → A → Prop)
    (knowing acting : A)
    (guidance : directs knowing acting)
    (practicalPriority : ∀ x y, directs x y → precedesInLife x y)
    (textualPriority : ∀ x y, precedesInLife x y → precedesInCode x y) :
    precedesInCode knowing acting := textualPriority knowing acting (practicalPriority knowing acting guidance)

/-- II-II.16.2, arg. 2. The objection recalls the injunction to teach children and grandchildren in Deuteronomy 4 and the prior act of learning needed by the teacher. -/
theorem the_teacher_must_first_learn_but_a_command_to_teach_does_not_alone_specify_the_wording_for_learners
    {P : Type}
    (teachesFromKnowledge hasLearned isPrepared : P → Prop)
    (elder : P)
    (teachingAct : teachesFromKnowledge elder)
    (competence : ∀ p, teachesFromKnowledge p → isPrepared p)
    (preparation : ∀ p, isPrepared p → hasLearned p) :
    hasLearned elder := preparation elder (competence elder teachingAct)

/-- II-II.16.2, arg. 3. Malachi and Hosea associate priestly office with knowing the law, while Deuteronomy 17 expressly instructs the king. The objection argues from greater need to an express instruction. -/
theorem the_comparison_of_king_and_priest_needs_a_rule_about_separately_stating_the_more_necessary_duty
    {R : Type}
    (greaterNeed : R → R → Prop)
    (expressCommand : R → Prop)
    (priest king : R)
    (propheticTexts : greaterNeed priest king)
    (deuteronomy : expressCommand king)
    (parity : ∀ x y, greaterNeed x y → expressCommand y → expressCommand x) :
    expressCommand priest := parity priest king propheticTexts deuteronomy

/-- II-II.16.2, arg. 4. The objection tests a temporal reading of the injunction in Deuteronomy 6 against the inability to meditate consciously while asleep. -/
theorem a_continuous_conscious_meditation_cannot_extend_to_every_moment_of_sleep
    {T : Type}
    (sleeping consciouslyMeditating : T → Prop)
    (moment : T)
    (asleep : sleeping moment)
    (mentalAct : ∀ t, sleeping t → ¬ consciouslyMeditating t) :
    ¬ (∀ t, consciouslyMeditating t) := fun h => mentalAct moment asleep (h moment)

/-- II-II.16.2, s. c.. In Deuteronomy 4, hearers of the precepts are represented as calling the people wise and understanding. The claim concerns the recognition attributed to those witnesses. -/
theorem deuteronomy_links_hearing_the_law_with_a_public_judgment_that_its_people_are_wise
    {P : Type}
    (hearsPrecepts callsPeopleWise callsPeopleUnderstanding : P → Prop)
    (witness : P)
    (hearing : hearsPrecepts witness)
    (scripturalReport : ∀ p, hearsPrecepts p → callsPeopleWise p ∧ callsPeopleUnderstanding p) :
    ∃ p, hearsPrecepts p ∧ callsPeopleWise p ∧ callsPeopleUnderstanding p := ⟨witness, hearing, scripturalReport witness hearing⟩

/-- II-II.16.2, ad 1. Aquinas reads the law’s precepts as the material of the promised wisdom, which gives their presentation priority over an instruction to study them. -/
theorem learning_these_particular_precepts_requires_that_their_content_be_proposed
    {T : Type}
    (preceptsProposed ableToStudyThosePrecepts : T → Prop)
    (earlier : T)
    (notYetGiven : ¬ preceptsProposed earlier)
    (dependsOnContent : ∀ t, ableToStudyThosePrecepts t → preceptsProposed t) :
    ¬ ableToStudyThosePrecepts earlier := fun h => notYetGiven (dependsOnContent earlier h)

/-- II-II.16.2, ad 2. The reply distinguishes the persons directly addressed by the law from children who receive instruction from their elders. -/
theorem a_precept_addressed_to_a_teacher_can_reach_a_learner_through_that_teacher
    {P : Type}
    (directlyAddressed reachesLearner : P → Prop)
    (teaches : P → P → Prop)
    (elder child : P)
    (direct : directlyAddressed elder)
    (instruction : teaches elder child)
    (transmission : ∀ e c, directlyAddressed e → teaches e c → reachesLearner c) :
    ∃ e, directlyAddressed e ∧ teaches e child ∧ reachesLearner child := ⟨elder, direct, instruction, transmission elder child direct instruction⟩

/-- II-II.16.2, ad 3. Aquinas takes knowledge of the law to be annexed to priestly office. Its obligation can therefore be understood through appointment itself. -/
theorem appointment_to_an_office_can_already_include_a_duty_of_learning
    {P : Type}
    (appointedPriest entrustedWithLaw mustLearnLaw : P → Prop)
    (priest : P)
    (appointment : appointedPriest priest)
    (office : ∀ p, appointedPriest p → entrustedWithLaw p)
    (annexedDuty : ∀ p, entrustedWithLaw p → mustLearnLaw p) :
    mustLearnLaw priest := annexedDuty priest (office priest appointment)

/-- II-II.16.2, ad 4. The reply interprets going to sleep as a time for reflection and construes the wider injunction as directing what one does according to the law. -/
theorem regulation_of_every_act_by_law_is_compatible_with_an_interval_without_explicit_meditation
    {A : Type}
    (regulatedByLaw consciouslyConsidersLaw : A → Prop)
    (interval : A)
    (direction : ∀ a, regulatedByLaw a)
    (noOccurrentThought : ¬ consciouslyConsidersLaw interval) :
    (∀ a, regulatedByLaw a) ∧ ¬ (∀ a, consciouslyConsidersLaw a) := ⟨direction, fun h => noOccurrentThought (h interval)⟩

end Aquinas.PreceptsAndTheirReceptionDisputed
