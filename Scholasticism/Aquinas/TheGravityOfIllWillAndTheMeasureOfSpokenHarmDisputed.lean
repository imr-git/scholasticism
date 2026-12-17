import Scholasticism.Aquinas.SpeechActsDivineJudgmentAndTheCreaturesNamedInScriptureDisputed

namespace Aquinas.TheGravityOfIllWillAndTheMeasureOfSpokenHarmDisputed

/-- II-II.76.3, arg. 1. The objection quotes a homily enumerating certain curses among lesser faults. A case falling in that class suffices to defeat an unrestricted generalization. -/
theorem the_homily_attributed_to_augustine_establishes_a_minor_case_only_if_read_with_the_relevant_scope
    {A : Type}
    (calledCurse lightFault mortal : A → Prop)
    (utterance : A)
    (word : calledCurse utterance)
    (homily : lightFault utterance)
    (grades : ∀ a, lightFault a → ¬ mortal a) :
    ¬ (∀ a, calledCurse a → mortal a) := fun h => grades utterance homily (h utterance word)

/-- II-II.76.3, arg. 2. The objection adduces a slight movement of mind. A sudden act lacking deliberation illustrates the earlier distinction between a description grave in kind and full mortal imputation. -/
theorem the_objection_from_a_light_movement_of_mind_depends_on_the_degree_of_deliberation
    {A : Type}
    (graveKind deliberate fullyMortal : A → Prop)
    (utterance : A)
    (matter : graveKind utterance)
    (sudden : ¬ deliberate utterance)
    (humanAct : ∀ a, fullyMortal a → deliberate a) :
    graveKind utterance ∧ ¬ fullyMortal utterance := Aquinas.MoralVenialMortal.lack_of_deliberation_prevents_full_mortal_imputation graveKind deliberate fullyMortal utterance matter sudden humanAct

/-- II-II.76.3, arg. 3. The objector reasons from the existence of a deed that is not grave to the status of words. The consequence concerns an actual pair of cases only given a bound on their respective gravity. -/
theorem the_comparison_with_a_deed_cannot_make_every_speech_act_light_without_a_corresponding_comparison_of_instances
    (wordGravity deedGravity threshold : Nat)
    (oneCase : deedGravity < threshold)
    (comparison : wordGravity ≤ deedGravity) :
    wordGravity < threshold := Nat.lt_of_le_of_lt comparison oneCase

/-- II-II.76.3, s. c.. The contrary cites 1 Corinthians 6. It reasons to mortal fault under a premise about the meaning of exclusion from the kingdom. -/
theorem the_pauline_warning_in_first_corinthians_is_joined_to_a_theological_condition_on_exclusion_from_the_kingdom
    {C : Type}
    (excludedFromKingdom mortal : C → Prop)
    (caseInText : C)
    (paul : excludedFromKingdom caseInText)
    (judgment : ∀ c, excludedFromKingdom c → mortal c) :
    mortal caseInText := judgment caseInText paul

/-- II-II.76.3, ad arg.. Aquinas refers all three objections back to the body, which identifies slight matter and a slight or sudden affect as two possible grounds for a lesser judgment. -/
theorem the_collective_reply_qualifies_the_general_gravity_by_the_smallness_of_the_evil_or_the_speakers_inadvertence
    {C : Type}
    (slightMatter lacksPurpose canBeLight : C → Prop)
    (caseInPoint : C)
    (qualification : slightMatter caseInPoint ∨ lacksPurpose caseInPoint)
    (objectLimit : ∀ c, slightMatter c → canBeLight c)
    (willLimit : ∀ c, lacksPurpose c → canBeLight c) :
    canBeLight caseInPoint := qualification.elim (objectLimit caseInPoint) (willLimit caseInPoint)

/-- II-II.76.4, arg. 1. The objection cites Jude and its gloss on Michael, then treats a curse as blasphemy without qualification. Lexical application in one passage does not establish a universal identity. -/
theorem the_reading_of_jude_needs_a_distinction_between_a_term_used_for_blasphemy_and_its_extension_to_every_curse
    {A : Type}
    (calledCurse blasphemy : A → Prop)
    (caseInText otherCase : A)
    (jude : blasphemy caseInText)
    (usage : calledCurse caseInText)
    (differentCase : calledCurse otherCase)
    (scopeLimit : ¬ blasphemy otherCase) :
    (∃ a, calledCurse a ∧ blasphemy a) ∧ ¬ (∀ a, calledCurse a → blasphemy a) := ⟨⟨caseInText, usage, jude⟩, fun h => scopeLimit (h otherCase differentCase)⟩

/-- II-II.76.4, arg. 2. The objector equates malicious wishing with grave injury in the relevant respect and infers a rank above detraction. The ranking follows if the same gravity measure is used throughout. -/
theorem the_comparison_attributed_to_chrysostom_requires_agreement_on_the_respect_being_compared
    (utterance deed detraction : Nat)
    (comparison : utterance = deed)
    (gravity : detraction < deed) :
    detraction < utterance := comparison ▸ gravity

/-- II-II.76.4, arg. 3. The objection argues that causing a loss differs from reporting it. Its inference applies only to words with the causal role assumed. -/
theorem the_comparison_between_a_cause_and_a_sign_depends_on_the_utterance_having_causal_force
    {A : Type}
    (merelyReports bringsAbout : A → Prop)
    (news : A)
    (report : merelyReports news)
    (noCausation : ¬ bringsAbout news) :
    ¬ (∀ a, merelyReports a → bringsAbout a) := fun h => noCausation (h news report)

/-- II-II.76.4, s. c.. The contrary considers a broad usage admitting a good use and contrasts detraction under its formal description. The comparison establishes a difference in scope. -/
theorem a_permissible_use_of_adverse_words_distinguishes_the_broad_expression_from_detraction_as_a_wrong
    {A : Type}
    (adverseWords formalDetraction permissible : A → Prop)
    (justWarning : A)
    (speech : adverseWords justWarning)
    (justPurpose : permissible justWarning)
    (injustice : ∀ a, formalDetraction a → ¬ permissible a) :
    adverseWords justWarning ∧ ¬ formalDetraction justWarning := ⟨speech, fun h => injustice justWarning h justPurpose⟩

/-- II-II.76.4, ad 1. The reply relates blasphemy to speech against the creature specifically as God’s creature. A judgment of fault uses a different respect, whether one considers detraction or a curse. -/
theorem an_attack_on_creation_as_creation_has_a_different_formal_object_from_a_judgment_about_fault
    {R : Type}
    (targetsDivineWork : R → Prop)
    (asCreated asFault : R)
    (creation : targetsDivineWork asCreated)
    (distinction : ¬ targetsDivineWork asFault) :
    asCreated ≠ asFault := fun h => distinction (h ▸ creation)

/-- II-II.76.4, ad 2. Aquinas limits the comparison in Chrysostom to the will. An external act and its effects supply a further distinction even with agreement of intention. -/
theorem two_acts_can_agree_in_ill_will_while_differing_in_whether_the_external_loss_occurred
    {A : Type}
    (willsInjury causedLoss : A → Prop)
    (wish act : A)
    (one : willsInjury wish)
    (other : willsInjury act)
    (mereWish : ¬ causedLoss wish)
    (outcome : causedLoss act) :
    willsInjury wish ∧ willsInjury act ∧ wish ≠ act := ⟨one, other, fun h => mereWish (h.symm ▸ outcome)⟩

/-- II-II.76.4, ad 3. The reply expressly restricts the third objection to a command. A mere wish lacks the command’s stipulated causal role. -/
theorem restricting_the_causal_argument_to_commands_leaves_the_optative_case_separate
    {A : Type}
    (command causalArgumentApplies wishOnly : A → Prop)
    (expression : A)
    (optative : wishOnly expression)
    (modes : ∀ a, wishOnly a → ¬ command a)
    (objectionScope : ∀ a, causalArgumentApplies a → command a) :
    ¬ causalArgumentApplies expression := fun h => modes expression optative (objectionScope expression h)

end Aquinas.TheGravityOfIllWillAndTheMeasureOfSpokenHarmDisputed
