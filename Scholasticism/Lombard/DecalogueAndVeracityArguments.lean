import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments
namespace Lombard

/-- III.37.1–3. The first solution to the difficulty of an idol being nothing. SCTA pl-l3d37c1-d1e131, pl-l3d37c2-d1e112, pl-l3d37c2-d1e121, pl-l3d37c2-d1e130, pl-l3d37c2-d1e140. -/
theorem a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered {Artifact : Type}
    (idol : Artifact)
    (hasForm made setForWorship disorder : Artifact → Prop)
    (matter : hasForm idol)
    (creation : ∀ x, hasForm x → made x)
    (setting : setForWorship idol)
    (perversion : ∀ x, setForWorship x → disorder x) :
    (made idol ∧ disorder idol) ∧ ¬ (∀ x, made x → ¬ disorder x) := by
  have object := creation idol matter
  have abuse := perversion idol setting
  exact ⟨⟨object, abuse⟩, fun all => all idol object abuse⟩

/-- III.37.5. The judge supplies a counterexample to the unrestricted test of injustice. SCTA pl-l3d37c5-d1e112, pl-l3d37c5-d1e115, pl-l3d37c5-d1e127, pl-l3d37c5-d1e133. -/
theorem the_unqualified_reciprocity_rule_would_condemn_even_a_just_judgment {Act : Type}
    (sentence : Act)
    (wouldDislike authorized justified unjust : Act → Prop)
    (unwelcome : wouldDislike sentence)
    (judicial : authorized sentence)
    (valid : ∀ a, authorized a → justified a)
    (opposed : ∀ a, justified a → ¬ unjust a) :
    justified sentence ∧ ¬ (∀ a, wouldDislike a → unjust a) := by
  have just := valid sentence judicial
  exact ⟨just, fun all => opposed sentence just (all sentence unwelcome)⟩

/-- III.38.1–2. Reward for mercy does not transfer to every contributing means. SCTA pl-l3d38c1-d1e118, pl-l3d38c1-d1e125, pl-l3d38c1-d1e137, pl-l3d38c2-d1e130. -/
theorem a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable {Act : Type}
    (rescue lie : Act)
    (rewarded faulty : Act → Prop)
    (contributes : Act → Act → Prop)
    (mercy : rewarded rescue)
    (means : contributes lie rescue)
    (fault : faulty lie)
    (quaFault : ∀ a, faulty a → ¬ rewarded a) :
    (rewarded rescue ∧ ¬ rewarded lie) ∧ ¬ (∀ x y, contributes x y → rewarded y → rewarded x) := by
  have difference := quaFault lie fault
  exact ⟨⟨mercy, difference⟩, fun transfer => difference (transfer lie rescue means mercy)⟩

/-- III.38.3–5. Objective truth and accordance with the speaker’s mind diverge in two directions. SCTA pl-l3d38c3-d1e118, pl-l3d38c4-d1e130, pl-l3d38c4-d1e134, pl-l3d38c4-d1e143, pl-l3d38c4-d1e146, pl-l3d38c5-d1e112. -/
theorem a_true_statement_can_be_insincere_and_a_false_statement_can_be_sincerely_believed {Utterance : Type}
    (insincere mistaken : Utterance)
    (trueContent accords : Utterance → Prop)
    (first : trueContent insincere ∧ ¬ accords insincere)
    (second : ¬ trueContent mistaken ∧ accords mistaken) :
    ¬ (∀ u, trueContent u → accords u) ∧ ¬ (∀ u, accords u → trueContent u) := by
  exact ⟨fun all => first.2 (all insincere first.1), fun all => second.1 (all mistaken second.2)⟩

/-- III.38.6. Ignorance with suspension of judgment does not produce the error of assenting to a falsehood. SCTA pl-l3d38c6-d1e115. -/
theorem ignorance_does_not_of_itself_commit_the_judgment_to_a_false_proposition {Person : Type}
    (hearer : Person)
    (ignorant approvesFalse errs : Person → Prop)
    (lacksKnowledge : ignorant hearer)
    (suspension : ¬ approvesFalse hearer)
    (condition : ∀ p, errs p → approvesFalse p) :
    ignorant hearer ∧ ¬ (∀ p, ignorant p → errs p) := by
  exact ⟨lacksKnowledge, fun all => suspension (condition hearer (all hearer lacksKnowledge))⟩

/-- III.38. Jacob’s words on Augustine’s reading. SCTA pl-l3d38c6-d1e130, pl-l3d38c6-d1e133. -/
theorem a_figurative_reference_can_be_true_where_the_literal_identification_is_false {Speaker Referent : Type}
    (jacob : Speaker)
    (elder fulfillment : Referent)
    (literal intended : Speaker → Referent)
    (trueOf : Referent → Prop)
    (wording : literal jacob = elder)
    (prophetic : intended jacob = fulfillment)
    (literalFalse : ¬ trueOf elder)
    (figurativeTrue : trueOf fulfillment) :
    literal jacob ≠ intended jacob ∧ trueOf (intended jacob) := by
  rw [wording, prophetic]
  exact ⟨fun h => literalFalse (h ▸ figurativeTrue), figurativeTrue⟩

/-- III.37. The part-for-whole interpretation is applied to sexual offenses and the taking of property. SCTA pl-l3d37c4-d1e115, pl-l3d37c4-d1e124. -/
theorem a_command_named_for_one_offense_can_cover_distinct_cases_of_the_interpreted_kind {Act : Type}
    (theft robbery : Act)
    (illicitTaking forbidden : Act → Prop)
    (named : illicitTaking theft)
    (violent : illicitTaking robbery)
    (different : theft ≠ robbery)
    (reading : ∀ x, illicitTaking x → forbidden x) :
    forbidden theft ∧ forbidden robbery ∧ (∃ x, forbidden x ∧ x ≠ theft) := by
  exact ⟨reading theft named, reading robbery violent, ⟨robbery, reading robbery violent, Ne.symm different⟩⟩

/-- III.37. Lombard ascribes remission to the whole Trinity while appropriating it to the Spirit of adoption. SCTA pl-l3d37c3-d1e112. -/
theorem appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him {Person Work : Type}
    (father spirit : Person)
    (remission : Work)
    (operates speciallyNamed : Person → Work → Prop)
    (persons : father ≠ spirit)
    (common : operates father remission ∧ operates spirit remission)
    (adoption : speciallyNamed spirit remission) :
    speciallyNamed spirit remission ∧ (∃ p, p ≠ spirit ∧ operates p remission) ∧ ¬ (∀ p, operates p remission → p = spirit) := by
  exact ⟨adoption, ⟨father, persons, common.1⟩, fun onlySpirit => persons (onlySpirit father common.1)⟩

/-- III.37. Jerome’s sentence spans two SCTA paragraphs. It explains a use of nothing in relation to true being. SCTA pl-l3d37c2-d1e143, pl-l3d37c2-d1e152. -/
theorem a_fault_can_be_named_nothing_in_a_privative_sense_without_erasing_the_agent_or_the_act {Aspect : Type}
    (act defect : Aspect)
    (positive fallsShort calledNothing : Aspect → Prop)
    (action : positive act)
    (privation : fallsShort defect)
    (deficiency : ∀ a, fallsShort a → ¬ positive a)
    (usage : ∀ a, fallsShort a → calledNothing a) :
    calledNothing defect ∧ act ≠ defect := by
  exact ⟨usage defect privation, fun same => deficiency defect privation (same ▸ action)⟩

/-- III.38. Augustine orders eight kinds of falsehood and rejects an inference from lesser gravity to sinlessness. SCTA pl-l3d38c2-d1e124, pl-l3d38c2-d1e130, pl-l3d38c2-d1e137. -/
theorem different_degrees_of_gravity_among_lies_do_not_supply_a_permissible_kind {Kind : Type}
    (grave protective : Kind)
    (gravity : Kind → Nat)
    (lie excuse : Kind → Prop)
    (serious : lie grave)
    (protects : lie protective)
    (less : gravity protective < gravity grave)
    (moral : ∀ k, lie k → ¬ excuse k) :
    ¬ excuse protective ∧ (∃ x y, lie x ∧ lie y ∧ gravity x < gravity y ∧ ¬ excuse x) := by
  have culpable := moral protective protects
  exact ⟨culpable, ⟨protective, grave, protects, serious, less, culpable⟩⟩

/-- III.37. Origen distinguishes inventions without a real counterpart from representations of something found in creation. Augustine reads both under the prohibition of worship. SCTA pl-l3d37c1-d1e131. -/
theorem origens_image_and_likeness_distinction_depends_on_a_model_while_augustines_prohibition_covers_both {Artifact : Type}
    (invention portrait : Artifact)
    (hasModel madeForWorship prohibited : Artifact → Prop)
    (imagined : ¬ hasModel invention)
    (observed : hasModel portrait)
    (firstUse : madeForWorship invention)
    (secondUse : madeForWorship portrait)
    (commandment : ∀ a, madeForWorship a → prohibited a) :
    invention ≠ portrait ∧ prohibited invention ∧ prohibited portrait := by
  exact ⟨fun same => imagined (same ▸ observed), commandment invention firstUse, commandment portrait secondUse⟩

/-- III.38. Augustine grounds his judgment in the communicative end of words and distinguishes it from the consequences to a hearer. SCTA pl-l3d38c5-d1e112. -/
theorem using_words_against_ones_judgment_fails_the_end_of_assertion_even_without_an_injured_hearer {Utterance Content : Type}
    (statement : Utterance)
    (said judged : Utterance → Content)
    (oughtInThisUse injures : Utterance → Prop)
    (deception : said statement ≠ judged statement)
    (purpose : ∀ u, oughtInThisUse u → said u = judged u)
    (noInjury : ¬ injures statement) :
    ¬ oughtInThisUse statement ∧ ¬ (∀ u, ¬ injures u → oughtInThisUse u) := by
  have misuse : ¬ oughtInThisUse statement := fun right => deception (purpose statement right)
  exact ⟨misuse, fun harmless => misuse (harmless statement noInjury)⟩

/-- III.38. Augustine distinguishes the benefit of lying from its justification by analogy with benefiting another through theft or adultery. SCTA pl-l3d38c5-d1e112. -/
theorem the_benefit_of_a_lie_cannot_supply_a_universal_permission_any_more_than_the_benefit_of_theft {Act : Type}
    (theft falsehood : Act)
    (forbiddenKind benefits permitted : Act → Prop)
    (theftKind : forbiddenKind theft)
    (helpfulTheft : benefits theft)
    (limit : ∀ a, forbiddenKind a → ¬ permitted a)
    (helpfulLie : benefits falsehood)
    (dishonesty : forbiddenKind falsehood) :
    ¬ (∀ a, benefits a → permitted a) ∧ (benefits falsehood ∧ ¬ permitted falsehood) := by
  have insufficient := a_proposed_good_end_does_not_permit_every_act theft forbiddenKind benefits permitted theftKind helpfulTheft limit
  exact ⟨insufficient, helpfulLie, limit falsehood dishonesty⟩

/-- III.37. Lombard divides sacrilegious taking into three cases according as the object, the place, or both are sacred. SCTA pl-l3d37c4-d1e133. -/
theorem three_cases_of_sacrilege_exhaust_takings_involving_a_sacred_object_or_a_sacred_place {Taking : Type}
    (sacredObject sacredPlace sacrilege : Taking → Prop)
    (classification : ∀ t, sacrilege t ↔ (sacredObject t ∨ sacredPlace t)) :
    ∀ t, sacrilege t ↔ ((sacredObject t ∧ sacredPlace t) ∨ (¬ sacredObject t ∧ sacredPlace t) ∨ (sacredObject t ∧ ¬ sacredPlace t)) := by
  classical
  intro t
  constructor
  · intro isSacrilege
    rcases (classification t).1 isSacrilege with object | place
    · by_cases place : sacredPlace t
      · exact Or.inl ⟨object, place⟩
      · exact Or.inr (Or.inr ⟨object, place⟩)
    · by_cases object : sacredObject t
      · exact Or.inl ⟨object, place⟩
      · exact Or.inr (Or.inl ⟨object, place⟩)
  · intro cases
    apply (classification t).2
    rcases cases with both | place | object
    · exact Or.inl both.1
    · exact Or.inr place.2
    · exact Or.inl object.1

/-- III.37. Jerome’s winter loan of ten measures of grain for a harvest repayment of fifteen is a counterexample to restricting usury to money. The precept includes the illicit surplus through the intermediate classification as rapine. SCTA pl-l3d37c4-d1e140, pl-l3d37c4-d1e143, pl-l3d37c4-d1e152, pl-l3d37c4-d1e158. -/
theorem the_surplus_of_five_measures_in_jeromes_grain_loan_falls_under_the_prohibition_of_rapine {Act : Type}
    (theft grainLoan : Act)
    (lent demanded : Act → Nat)
    (money usury rapine illicitTaking forbidden : Act → Prop)
    (winter : lent grainLoan = 10)
    (harvest : demanded grainLoan = 15)
    (grain : ¬ money grainLoan)
    (surplus : ∀ a, lent a < demanded a → usury a)
    (rapacity : ∀ a, usury a → rapine a)
    (illicit : ∀ a, rapine a → illicitTaking a)
    (named : illicitTaking theft)
    (different : theft ≠ grainLoan)
    (reading : ∀ a, illicitTaking a → forbidden a) :
    demanded grainLoan = lent grainLoan + 5 ∧ usury grainLoan ∧ forbidden grainLoan ∧ ¬ (∀ a, usury a → money a) := by
  have more : lent grainLoan < demanded grainLoan := by rw [winter, harvest]; decide
  have unjust := surplus grainLoan more
  have covered := a_command_named_for_one_offense_can_cover_distinct_cases_of_the_interpreted_kind theft grainLoan illicitTaking forbidden named (illicit grainLoan (rapacity grainLoan unjust)) different reading
  exact ⟨by rw [winter, harvest], unjust, covered.2.1, fun monetary => grain (monetary grainLoan unjust)⟩

/-- III.37. A second school interprets being natural normatively by service to divine justice. Failure of that condition excludes the idol under this description without licensing a negative converse from the universal about natural forms. Compare pl-l3d37c2-d1e130 and pl-l3d37c2-d1e140. SCTA pl-l3d37c2-d1e155. -/
theorem the_second_reply_excludes_the_idol_from_natural_forms_by_its_relation_to_justice {Form : Type}
    (image liveForm : Form)
    (servesJustice harmsCreatedNature natural : Form → Prop)
    (account : ∀ x, natural x ↔ servesJustice x ∧ ¬ harmsCreatedNature x)
    (idolUse : ¬ servesJustice image)
    (ordered : servesJustice liveForm)
    (integrity : ¬ harmsCreatedNature liveForm) :
    ¬ natural image ∧ natural liveForm ∧ (∃ fromGod : Form → Prop, (∀ x, natural x → fromGod x) ∧ fromGod image) ∧ (∃ fromGod : Form → Prop, (∀ x, natural x → fromGod x) ∧ ¬ fromGod image) := by
  have excluded : ¬ natural image := fun h => idolUse ((account image).1 h).1
  refine ⟨excluded, (account liveForm).2 ⟨ordered, integrity⟩, ?_, ?_⟩
  · exact ⟨fun _ => True, fun _ _ => True.intro, True.intro⟩
  · exact ⟨natural, fun _ h => h, excluded⟩

/-- III.37. Lombard reads the second precept literally of an idle invocation, and allegorically of refusing to place the divine Son under the vanity attributed to creation. SCTA pl-l3d37c2-d1e158, pl-l3d37c2-d1e164, pl-l3d37c2-d1e171. -/
theorem the_allegory_of_the_second_commandment_excludes_a_created_divinity_without_replacing_the_rule_on_oaths {Being Act : Type}
    (son : Being)
    (vainOath : Act)
    (created subjectToVanity : Being → Prop)
    (invokesInVain prohibited : Act → Prop)
    (creatures : ∀ x, created x → subjectToVanity x)
    (divineEquality : ¬ subjectToVanity son)
    (exampleOath : invokesInVain vainOath)
    (letter : ∀ act, invokesInVain act → prohibited act) :
    ¬ created son ∧ prohibited vainOath ∧ (∀ x, ¬ subjectToVanity x → ¬ created x) := by
  exact ⟨fun made => divineEquality (creatures son made), letter vainOath exampleOath, fun x without made => without (creatures x made)⟩

/-- III.37. The spiritual rest from vice here and the promised contemplation hereafter are expected from the Spirit. Lombard guards the appropriation by naming Father and Son as co-workers. SCTA pl-l3d37c2-d1e180, pl-l3d37c3-d1e112. -/
theorem the_two_spiritual_sabbaths_are_related_to_the_spirit_without_excluding_father_or_son {Person Work : Type}
    (father son spirit : Person)
    (restNow visionLater : Work)
    (operates speciallyNamed : Person → Work → Prop)
    (persons : father ≠ spirit)
    (stages : restNow ≠ visionLater)
    (shared : ∀ w, (w = restNow ∨ w = visionLater) → operates father w ∧ operates son w ∧ operates spirit w)
    (gift : ∀ w, (w = restNow ∨ w = visionLater) → speciallyNamed spirit w) :
    restNow ≠ visionLater ∧ (∀ w, (w = restNow ∨ w = visionLater) → speciallyNamed spirit w ∧ operates son w ∧ ¬ (∀ p, operates p w → p = spirit)) := by
  refine ⟨stages, ?_⟩
  intro w stage
  have co := shared w stage
  have appropriation := appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him father spirit w operates speciallyNamed persons ⟨co.1, co.2.2⟩ (gift w stage)
  exact ⟨appropriation.1, co.2.1, appropriation.2.2⟩

/-- III.37. The explicitly enunciated content of the Mosaic letter is distinguished from its spiritual sense and from what the Gospel now enunciates. SCTA pl-l3d37c3-d1e144, pl-l3d37c4-d1e112. -/
theorem the_gospel_makes_an_inward_prohibition_explicit_while_preserving_the_spiritual_reading_of_the_law {Case : Type}
    (outward inward : Case)
    (lawLetter lawSpiritual gospelLetter : Case → Prop)
    (written : lawLetter outward)
    (unexpressed : ¬ lawLetter inward)
    (innerRule : lawSpiritual inward)
    (gospel : ∀ x, lawSpiritual x → gospelLetter x) :
    (lawLetter outward ∧ ¬ lawLetter inward) ∧ (lawSpiritual inward ∧ gospelLetter inward) ∧ ¬ (∀ x, gospelLetter x → lawLetter x) ∧ outward ≠ inward := by
  have explicitNow := gospel inward innerRule
  exact ⟨⟨written, unexpressed⟩, ⟨innerRule, explicitNow⟩, fun same => unexpressed (same inward explicitNow), fun eq => unexpressed (eq ▸ written)⟩

/-- III.38. The openly playful utterance in the threefold account of lies is excluded under the later definition requiring intention to deceive. Recognizing a joke is distinguished from a general claim that every failed deception was unintended. SCTA pl-l3d38c1-d1e121, pl-l3d38c3-d1e118, pl-l3d38c5-d1e121. -/
theorem a_recognized_joke_can_fit_the_earlier_threefold_list_while_failing_the_definition_with_deceptive_intention {Utterance : Type}
    (joke : Utterance)
    (calledLie falseSign intendsDeceit strictLie receivedAsJoke takenLiterally : Utterance → Prop)
    (classified : calledLie joke)
    (untrue : falseSign joke)
    (openPlay : receivedAsJoke joke ∧ ¬ intendsDeceit joke)
    (hearing : ∀ x, receivedAsJoke x → ¬ takenLiterally x)
    (criterion : ∀ x, strictLie x ↔ (falseSign x ∧ intendsDeceit x)) :
    (calledLie joke ∧ falseSign joke ∧ ¬ takenLiterally joke) ∧ ¬ strictLie joke ∧ ¬ (∀ x, calledLie x → strictLie x) := by
  have outside : ¬ strictLie joke := fun h => openPlay.2 ((criterion joke).1 h).2
  exact ⟨⟨classified, untrue, hearing joke openPlay.1⟩, outside, fun same => outside (same joke classified)⟩

/-- III.38. Augustine illustrates the difference between concealing a truth and saying what is false when seeking to avoid betraying another to death. SCTA pl-l3d38c1-d1e128. -/
theorem withholding_disclosure_allows_protection_without_a_false_assertion {Response : Type}
    (silence : Response)
    (asserts givesAway falseAssertion protects : Response → Prop)
    (withheld : ¬ asserts silence)
    (withDiscretion : ¬ givesAway silence)
    (falseRequiresSpeech : ∀ r, falseAssertion r → asserts r)
    (safety : ∀ r, ¬ givesAway r → protects r) :
    (protects silence ∧ ¬ falseAssertion silence) ∧ ¬ (∀ r, protects r → falseAssertion r) ∧ (∃ r, ¬ givesAway r ∧ ¬ falseAssertion r) := by
  have noFalse : ¬ falseAssertion silence := fun h => withheld (falseRequiresSpeech silence h)
  have care := safety silence withDiscretion
  exact ⟨⟨care, noFalse⟩, fun forced => noFalse (forced silence care), ⟨silence, withDiscretion, noFalse⟩⟩

/-- III.37. A reported school construes false witness against one’s neighbor by reference to harm and lack of benefit to the one addressed. This is the wording of the initial restrictive proposal. SCTA pl-l3d37c5-d1e140, pl-l3d37c6-d1e112. -/
theorem the_reported_false_witness_restriction_excludes_a_case_without_injury_to_the_hearer_or_with_benefit_to_that_hearer {Utterance : Type}
    (harms benefits withinPrecept : Utterance → Prop)
    (restriction : ∀ u, withinPrecept u → harms u ∧ ¬ benefits u) :
    (∀ u, ¬ harms u → ¬ withinPrecept u) ∧ (∀ u, benefits u → ¬ withinPrecept u) := by
  exact ⟨fun u spared h => spared ((restriction u h).1), fun u gain h => (restriction u h).2 gain⟩

/-- III.38. The moral rule and the proposed narrower reading of the Decalogue have different extensions. Lombard states the narrower scope of this precept tentatively, while the general fault of lying is his conclusion. SCTA pl-l3d38c5-d1e112, pl-l3d38c5-d1e121. -/
theorem general_fault_in_lying_and_the_reported_scope_of_false_witness_do_not_coincide {Utterance Content : Type}
    (protective : Utterance)
    (said judged : Utterance → Content)
    (proper harms benefits fallsUnderPrecept : Utterance → Prop)
    (discrepancy : said protective ≠ judged protective)
    (purpose : ∀ u, proper u → said u = judged u)
    (noInjury : ¬ harms protective)
    (restricted : ∀ u, fallsUnderPrecept u → harms u ∧ ¬ benefits u) :
    (¬ proper protective ∧ ¬ fallsUnderPrecept protective) ∧ ¬ (∀ u, ¬ proper u → fallsUnderPrecept u) := by
  have fault := using_words_against_ones_judgment_fails_the_end_of_assertion_even_without_an_injured_hearer protective said judged proper harms discrepancy purpose noInjury
  have narrow := the_reported_false_witness_restriction_excludes_a_case_without_injury_to_the_hearer_or_with_benefit_to_that_hearer harms benefits fallsUnderPrecept restricted
  have outside := narrow.1 protective noInjury
  exact ⟨⟨fault.1, outside⟩, fun exhaustive => outside (exhaustive protective fault.1)⟩

/-- III.37. The first command of the second table includes both due reverence and the provision of necessities to parents. Meeting a single component leaves the other outstanding. SCTA pl-l3d37c3-d1e135. -/
theorem honor_of_parents_requires_both_due_reverence_and_provision_of_necessities {Child : Type}
    (courteous provider : Child)
    (reverence supplies honors : Child → Prop)
    (meaning : ∀ x, honors x ↔ reverence x ∧ supplies x)
    (courtesy : reverence courteous)
    (unprovided : ¬ supplies courteous)
    (maintenance : supplies provider)
    (disrespect : ¬ reverence provider) :
    (¬ honors courteous ∧ ¬ honors provider) ∧ ¬ (∀ x, reverence x → honors x) ∧ ¬ (∀ x, supplies x → honors x) := by
  have lacking : ¬ honors courteous := fun h => unprovided ((meaning courteous).1 h).2
  have disrespectful : ¬ honors provider := fun h => disrespect ((meaning provider).1 h).1
  exact ⟨⟨lacking, disrespectful⟩, (fun onlyRespect => lacking (onlyRespect courteous courtesy)), fun onlyProvision => disrespectful (onlyProvision provider maintenance)⟩

/-- III.37. Lombards gloss supplies the land of the living as the referent of the promised land. The interpretation can be tested against a short temporal life without equating the two horizons. SCTA pl-l3d37c3-d1e135. -/
theorem the_promise_read_of_the_land_of_the_living_can_hold_for_a_child_whose_temporal_life_is_short {Person Land : Type}
    (child : Person)
    (living present : Land)
    (honors : Person → Prop)
    (hasPromise : Person → Land → Prop)
    (livesLongHere : Person → Prop)
    (land : living ≠ present)
    (obedience : honors child)
    (promise : ∀ p, honors p → hasPromise p living)
    (shortLife : ¬ livesLongHere child) :
    (hasPromise child living ∧ living ≠ present) ∧ ¬ (∀ p, hasPromise p living → livesLongHere p) := by
  have promised := promise child obedience
  exact ⟨⟨promised, land⟩, fun temporal => shortLife (temporal child promised)⟩

/-- III.38. Lombard distinguishes what the first testimonies seem to suggest about beneficial falsehood from the further conjecture about a joke, especially when repeated. The first assessment is compatible with either verdict on the distinct joke. SCTA pl-l3d38c1-d1e134. -/
theorem the_suggested_verdict_on_a_perfect_speakers_helpful_lie_leaves_the_repeated_joke_for_a_further_judgment {Act : Type}
    (helpfulAct repeatedJoke : Act)
    (perfect benefits jokes repeats : Act → Prop)
    (first : perfect helpfulAct ∧ benefits helpfulAct)
    (second : perfect repeatedJoke ∧ jokes repeatedJoke ∧ repeats repeatedJoke)
    (distinctPurpose : ¬ benefits repeatedJoke) :
    (∃ grave : Act → Prop, (∀ x, perfect x → benefits x → grave x) ∧ (∀ x, ¬ perfect x → ¬ grave x) ∧ grave helpfulAct ∧ ¬ grave repeatedJoke) ∧ (∃ grave : Act → Prop, (∀ x, perfect x → benefits x → grave x) ∧ (∀ x, ¬ perfect x → ¬ grave x) ∧ grave helpfulAct ∧ grave repeatedJoke) := by
  constructor
  · exact ⟨fun x => perfect x ∧ benefits x, fun _ p b => ⟨p,b⟩, fun _ p h => p h.1, first, fun h => distinctPurpose h.2⟩
  · exact ⟨fun x => perfect x ∧ (benefits x ∨ (jokes x ∧ repeats x)), fun _ p b => ⟨p, Or.inl b⟩, fun _ p h => p h.1, ⟨first.1, Or.inl first.2⟩, ⟨second.1, Or.inr second.2⟩⟩

/-- III.38. The three kinds in the first division distinguish motive and manifest play. On the stricter definition the helpful and malicious intended deceptions can both be lies while differing in malignity. An open joke is outside this stricter class. SCTA pl-l3d38c1-d1e115, pl-l3d38c1-d1e118, pl-l3d38c1-d1e121, pl-l3d38c1-d1e131, pl-l3d38c3-d1e118. -/
theorem a_recognized_joke_a_benevolent_deception_and_a_malicious_deception_do_not_have_the_same_reasons_for_their_classification {Utterance : Type}
    (play rescue malicious : Utterance)
    (calledLie falseSign intendsDeceit strictLie receivedAsJoke takenLiterally illWill : Utterance → Prop)
    (first : calledLie play ∧ falseSign play)
    (openPlay : receivedAsJoke play ∧ ¬ intendsDeceit play)
    (hearing : ∀ x, receivedAsJoke x → ¬ takenLiterally x)
    (criterion : ∀ x, strictLie x ↔ (falseSign x ∧ intendsDeceit x))
    (rescueCase : falseSign rescue ∧ intendsDeceit rescue ∧ ¬ illWill rescue)
    (harmfulCase : falseSign malicious ∧ intendsDeceit malicious ∧ illWill malicious) :
    (calledLie play ∧ ¬ strictLie play) ∧ (strictLie rescue ∧ ¬ illWill rescue) ∧ (strictLie malicious ∧ illWill malicious) ∧ ¬ (∀ x, strictLie x → illWill x) := by
  have playful := a_recognized_joke_can_fit_the_earlier_threefold_list_while_failing_the_definition_with_deceptive_intention play calledLie falseSign intendsDeceit strictLie receivedAsJoke takenLiterally first.1 first.2 openPlay hearing criterion
  have helpful := (criterion rescue).2 ⟨rescueCase.1, rescueCase.2.1⟩
  have harmful := (criterion malicious).2 ⟨harmfulCase.1, harmfulCase.2.1⟩
  exact ⟨⟨playful.1.1, playful.2.1⟩, ⟨helpful, rescueCase.2.2⟩, ⟨harmful, harmfulCase.2.2⟩, fun all => rescueCase.2.2 (all rescue helpful)⟩

/-- III.38. The last three in the eightfold division protect different goods. Their common protective purpose fails to determine an equal gravity or innocence. SCTA pl-l3d38c2-d1e115, pl-l3d38c2-d1e124, pl-l3d38c2-d1e130. -/
theorem what_money_life_and_bodily_integrity_have_in_common_as_protective_ends_does_not_fix_the_degree_of_every_protective_lie {Act : Type}
    (money life integrity : Act)
    (gravity : Act → Nat)
    (helpsOther harmsOther lies innocent : Act → Prop)
    (cases : (lies money ∧ helpsOther money ∧ ¬ harmsOther money) ∧ (lies life ∧ helpsOther life ∧ ¬ harmsOther life) ∧ (lies integrity ∧ helpsOther integrity ∧ ¬ harmsOther integrity))
    (ordered : gravity integrity < gravity life ∧ gravity life < gravity money)
    (fault : ∀ x, lies x → ¬ innocent x) :
    (gravity integrity < gravity money ∧ ¬ innocent integrity) ∧ ¬ (∀ x y, helpsOther x → ¬ harmsOther x → helpsOther y → ¬ harmsOther y → gravity x = gravity y) := by
  have graded := different_degrees_of_gravity_among_lies_do_not_supply_a_permissible_kind life integrity gravity lies innocent cases.2.1.1 cases.2.2.1 ordered.1 fault
  have strict := Nat.lt_trans ordered.1 ordered.2
  refine ⟨⟨strict, graded.1⟩, ?_⟩
  intro constant
  have eq := constant integrity money cases.2.2.2.1 cases.2.2.2.2 cases.1.2.1 cases.1.2.2
  exact (Nat.ne_of_lt strict) eq

/-- III.38. Augustine distinguishes the aim of helping or harming from the matter affected by false guidance, contrasting diversion of a traveler with corruption of a way of life. SCTA pl-l3d38c5-d1e152. -/
theorem the_traveler_misdirected_in_his_route_and_the_person_misdirected_in_his_way_of_life_supply_distinct_measures_of_harm {Act : Type}
    (travel doctrine : Act)
    (lies harmsInResult : Act → Prop)
    (harm : Act → Nat)
    (cases : lies travel ∧ lies doctrine)
    (orientation : harm travel < harm doctrine)
    (present : harmsInResult travel ∧ harmsInResult doctrine) :
    (∃ x y, lies x ∧ lies y ∧ harmsInResult x ∧ harmsInResult y ∧ harm x < harm y) ∧ ¬ (∀ x y, lies x → lies y → (harmsInResult x ↔ harmsInResult y) → harm x = harm y) := by
  have both : harmsInResult travel ↔ harmsInResult doctrine := ⟨fun _ => present.2, fun _ => present.1⟩
  exact ⟨⟨travel, doctrine, cases.1, cases.2, present.1, present.2, orientation⟩, fun same => (Nat.ne_of_lt orientation) (same travel doctrine cases.1 cases.2 both)⟩

/-- III.38. Augustine permits that a factual mistake can accidentally help a traveler, while distinguishing it from error about the moral course of life. SCTA pl-l3d38c6-d1e115. -/
theorem an_error_about_a_road_that_happens_to_spare_a_traveler_does_not_make_false_judgment_a_rule_of_good_conduct {Judgment : Type}
    (turn moralMistake : Judgment)
    (wrong protects rightConduct : Judgment → Prop)
    (detour : wrong turn ∧ protects turn)
    (wrongCourse : wrong moralMistake ∧ ¬ protects moralMistake)
    (prudence : ¬ rightConduct moralMistake) :
    (∃ x, wrong x ∧ protects x) ∧ ¬ (∀ x, wrong x → ¬ protects x) ∧ ¬ (∀ x, wrong x → protects x) ∧ ¬ (∀ x, wrong x → rightConduct x) := by
  exact ⟨⟨turn, detour⟩, fun never => never turn detour.1 detour.2, fun always => wrongCourse.2 (always moralMistake wrongCourse.1), fun always => prudence (always moralMistake wrongCourse.1)⟩

/-- III.37. The two forms Origen distinguishes can both be misused in worship. Augustine reads that use under the prohibition of another god. The example Aquinas adduces from the tabernacle checks the extension of the command. SCTA pl-l3d37c1-d1e124, pl-l3d37c1-d1e131. -/
theorem the_prohibition_on_setting_up_images_for_worship_does_not_forbid_every_representation_made_by_command {Artifact : Type}
    (invention portrait sanctuaryImage : Artifact)
    (hasModel madeForWorship prohibited represented commanded : Artifact → Prop)
    (imagined : ¬ hasModel invention)
    (observed : hasModel portrait)
    (firstCult : madeForWorship invention)
    (secondCult : madeForWorship portrait)
    (commandment : ∀ x, madeForWorship x → prohibited x)
    (ark : commanded sanctuaryImage)
    (figured : represented sanctuaryImage)
    (consistent : ∀ x, commanded x → ¬ prohibited x) :
    (invention ≠ portrait ∧ prohibited invention ∧ prohibited portrait) ∧ (¬ madeForWorship sanctuaryImage ∧ ¬ (∀ x, represented x → prohibited x)) := by
  have cases := origens_image_and_likeness_distinction_depends_on_a_model_while_augustines_prohibition_covers_both invention portrait hasModel madeForWorship prohibited imagined observed firstCult secondCult commandment
  have lawful := consistent sanctuaryImage ark
  exact ⟨cases,fun worship => lawful (commandment sanctuaryImage worship),fun total => lawful (total sanctuaryImage figured)⟩

/-- III.37. Lombard follows the three-and-seven division. Augustine spells out why taking two clauses as separate at the start and one at the end preserves ten, while leaving the prohibitions on these four kinds of violation in force. SCTA pl-l3d37c1-d1e131. -/
theorem separating_the_image_clause_and_joining_the_two_desires_can_leave_unchanged_which_acts_the_commandments_exclude {Agent : Type}
    (otherGod imageCult covetsSpouse covetsGoods keepsFourSix keepsThreeSeven : Agent → Prop)
    (fourSix : ∀ p, keepsFourSix p ↔ ((¬ otherGod p ∧ ¬ imageCult p) ∧ ¬ (covetsSpouse p ∨ covetsGoods p)))
    (threeSeven : ∀ p, keepsThreeSeven p ↔ (¬ (otherGod p ∨ imageCult p) ∧ (¬ covetsSpouse p ∧ ¬ covetsGoods p))) :
    (∀ p, keepsFourSix p ↔ keepsThreeSeven p) ∧ (∀ p, imageCult p ∨ covetsGoods p → ¬ keepsFourSix p ∧ ¬ keepsThreeSeven p) := by
  constructor
  · intro p
    rw [fourSix,threeSeven]
    exact ⟨fun ⟨⟨o,i⟩,c⟩ => ⟨fun h => h.elim o i,fun s => c (Or.inl s),fun g => c (Or.inr g)⟩,fun ⟨d,s,g⟩ => ⟨⟨fun o => d (Or.inl o),fun i => d (Or.inr i)⟩,fun h => h.elim s g⟩⟩
  · intro p violation
    constructor
    · intro kept
      have parts := (fourSix p).1 kept
      exact violation.elim parts.1.2 (fun g => parts.2 (Or.inr g))
    · intro kept
      have parts := (threeSeven p).1 kept
      exact violation.elim (fun i => parts.1 (Or.inr i)) parts.2.2

/-- III.37. Origen’s distinction concerns a model of the whole design. Real examples of its separate animal and human parts do not suffice for a single natural exemplar of their combination. SCTA pl-l3d37c2-d1e112, pl-l3d37c1-d1e131. -/
theorem the_real_parts_of_an_imagined_idol_need_not_have_one_natural_original_with_the_combined_form {Original : Type}
    (human dog : Original)
    (humanBody canineHead : Original → Prop)
    (body : humanBody human)
    (head : canineHead dog)
    (noWhole : ∀ x, humanBody x → ¬ canineHead x) :
    (∃ x, humanBody x) ∧ (∃ x, canineHead x) ∧ human ≠ dog ∧ ¬ (∃ x, humanBody x ∧ canineHead x) := by
  exact ⟨⟨human,body⟩,⟨dog,head⟩,fun same => noWhole human body (same.symm ▸ head),fun ⟨x,b,h⟩ => noWhole x b h⟩

/-- III.37. Augustine’s negative universal followed by an exception covers form, structure, concord of parts and substances capable of measure, number and weight. The positive threefold list is directly attested in the interlinear gloss on John 1:3. SCTA pl-l3d37c2-d1e130. -/
theorem the_exclusion_of_any_form_structure_or_concord_without_the_word_implies_the_positive_universal_for_each {Being : Type}
    (form structured concord measurableSubstance throughWord : Being → Prop)
    (exclusion : ¬ (∃ x, (form x ∨ structured x ∨ concord x ∨ measurableSubstance x) ∧ ¬ throughWord x)) :
    (∀ x, form x → throughWord x) ∧ (∀ x, structured x → throughWord x) ∧ (∀ x, concord x → throughWord x) ∧ (∀ x, measurableSubstance x → throughWord x) := by
  classical
  have positive : ∀ x, (form x ∨ structured x ∨ concord x ∨ measurableSubstance x) → throughWord x := by
    intro x kind
    by_contra missing
    exact exclusion ⟨x,kind,missing⟩
  exact ⟨fun x h => positive x (Or.inl h),fun x h => positive x (Or.inr (Or.inl h)),
    fun x h => positive x (Or.inr (Or.inr (Or.inl h))),fun x h => positive x (Or.inr (Or.inr (Or.inr h)))⟩

/-- III.37. The marginal reading of John 1:3 excludes from the made creatures the Word through whom all are made. The universal authorship of created reality remains compatible with the disorder of a particular object’s use. SCTA pl-l3d37c2-d1e121, pl-l3d37c2-d1e130, pl-l3d37c2-d1e140. -/
theorem the_gloss_on_the_creatures_made_through_the_word_excludes_the_word_from_that_class_even_where_an_artifact_is_misused {Being : Type}
    (word idol : Being)
    (created divine formed setForWorship disordered : Being → Prop)
    (makes : Being → Being → Prop)
    (throughWord : ∀ x, created x → makes word x)
    (noSelf : ∀ x, ¬ makes x x)
    (division : ∀ x, created x ∨ divine x)
    (form : formed idol)
    (natural : ∀ x, formed x → created x)
    (use : setForWorship idol)
    (perversion : ∀ x, setForWorship x → disordered x) :
    (divine word ∧ ¬ created word) ∧ (makes word idol ∧ disordered idol) ∧ word ≠ idol ∧ ¬ (∀ x, makes word x → ¬ disordered x) := by
  have status := the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures word created divine makes throughWord noSelf division
  have object := a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered idol formed created setForWorship disordered form natural use perversion
  have made := throughWord idol object.1.1
  exact ⟨⟨status.2,status.1⟩,⟨made,object.1.2⟩,fun same => status.1 (same.symm ▸ object.1.1),fun all => all idol made object.1.2⟩

/-- III.37. The Augustinian language about not making an idol’s human shape is reconciled by the first school by distinguishing existing form from the ordering of the object to worship. Keeping the same object fixed does not make the two respects interchangeable. SCTA pl-l3d37c2-d1e121, pl-l3d37c2-d1e140. -/
theorem a_shaped_object_originating_from_created_nature_and_the_worship_assigned_to_it_cannot_be_substituted_for_one_another {Object Aspect : Type}
    (idol : Object)
    (physicalShape culticOrdering : Aspect)
    (realForm assignedForWorship fromWord : Object → Aspect → Prop)
    (shape : realForm idol physicalShape)
    (assignment : assignedForWorship idol culticOrdering)
    (origin : ∀ x a, realForm x a → fromWord x a)
    (misuse : ∀ x a, assignedForWorship x a → ¬ fromWord x a) :
    (fromWord idol physicalShape ∧ ¬ fromWord idol culticOrdering) ∧ physicalShape ≠ culticOrdering ∧ ¬ (∀ x a b, fromWord x a → fromWord x b) := by
  have real := origin idol physicalShape shape
  have denied := misuse idol culticOrdering assignment
  exact ⟨⟨real,denied⟩,fun same => denied (same ▸ real),fun all => denied (all idol physicalShape culticOrdering real)⟩

/-- III.38. In Questions on the Heptateuch III.68 Augustine tentatively extends the midwives’ distinction to Rahab. His express inference from pardon to fault supplies the missing reason why the forgiven means cannot be what is rewarded as meritorious. SCTA pl-l3d38c1-d1e137. -/
theorem pardoning_the_falsehood_and_rewarding_the_rescue_do_not_assign_the_same_status_to_the_two_acts_in_rahabs_case {Act : Type}
    (rescue lie : Act)
    (rewarded pardoned faulty : Act → Prop)
    (contributes : Act → Act → Prop)
    (deliverance : rewarded rescue)
    (speech : contributes lie rescue)
    (mercy : pardoned lie)
    (forgivenFault : ∀ x, pardoned x → faulty x)
    (quaFault : ∀ x, faulty x → ¬ rewarded x) :
    (rewarded rescue ∧ pardoned lie ∧ faulty lie ∧ ¬ rewarded lie) ∧ rescue ≠ lie ∧ ¬ (∀ x y, contributes x y → rewarded y → rewarded x) := by
  have realFault := forgivenFault lie mercy
  have order := a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable rescue lie rewarded faulty contributes deliverance speech realFault quaFault
  exact ⟨⟨order.1.1,mercy,realFault,order.1.2⟩,(fun same => order.1.2 (same ▸ deliverance)),order.2⟩

/-- III.38. Enchiridion 22 rejects the inference from benefiting one person and avoiding another’s awareness of harm to the rightness of theft. The words describe what the two parties perceive and distinguish the owner from the beneficiary. SCTA pl-l3d38c1-d1e137. -/
theorem a_real_benefit_and_the_owners_failure_to_notice_a_loss_do_not_by_themselves_make_a_taking_just {Person Act : Type}
    (poor owner : Person)
    (taking : Act)
    (benefits noticesLoss hasTitle : Person → Act → Prop)
    (unauthorized sinful : Act → Prop)
    (receives : benefits poor taking)
    (unnoticed : ¬ noticesLoss owner taking)
    (right : hasTitle owner taking)
    (noTitle : ¬ hasTitle poor taking)
    (againstRight : unauthorized taking)
    (theft : ∀ x, unauthorized x → sinful x) :
    (poor ≠ owner ∧ benefits poor taking ∧ ¬ noticesLoss owner taking ∧ sinful taking) ∧ ¬ (∀ a, benefits poor a → ¬ noticesLoss owner a → ¬ sinful a) := by
  have fault := theft taking againstRight
  have people : poor ≠ owner := fun same => noTitle (same ▸ right)
  exact ⟨⟨people,receives,unnoticed,fault⟩,fun license => license taking receives unnoticed fault⟩

/-- III.38. Lombard follows Augustine’s conditional example of an adultery proposed to keep someone alive and allow future repentance. The Master’s transmitted conclusion calls the adultery grave; Enchiridion 22 itself concludes that it remains a sin. SCTA pl-l3d38c1-d1e137. -/
theorem the_hope_of_anothers_repentance_does_not_extend_the_suggested_mitigation_of_a_helpful_falsehood_to_every_rescue {Act : Type}
    (helpfulLie adultery : Act)
    (aimsToSave pardonableInExample grave sinful leavesRepentancePossible : Act → Prop)
    (first : aimsToSave helpfulLie ∧ pardonableInExample helpfulLie)
    (proposal : aimsToSave adultery ∧ leavesRepentancePossible adultery)
    (moralClass : grave adultery)
    (serious : ∀ x, grave x → sinful x ∧ ¬ pardonableInExample x) :
    (aimsToSave helpfulLie ∧ pardonableInExample helpfulLie) ∧ (aimsToSave adultery ∧ leavesRepentancePossible adultery ∧ sinful adultery ∧ ¬ pardonableInExample adultery) ∧ ¬ (∀ x, aimsToSave x → pardonableInExample x) := by
  have remaining := serious adultery moralClass
  exact ⟨first,⟨proposal.1,proposal.2,remaining⟩,fun transfer => remaining.2 (transfer adultery proposal.1)⟩

end Lombard
