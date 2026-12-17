import Scholasticism.Aquinas.TheGravityOfFalseSpeechAndTheGroundsOfRewardDisputed
import Scholasticism.Aquinas.PretenseAndHypocrisy

namespace Aquinas.SignsOfCharacterAndTheIntentionOfAProfessionDisputed

/-- II-II.111.1, arg. 1. The objection cites Christ on the road in Luke 24 and Abraham in Genesis 22. Its conclusion depends on taking the descriptions of figure and speech as instances of culpable simulation in the same sense. -/
theorem the_scriptural_examples_challenge_universal_fault_only_if_they_are_simulation_in_the_strict_sense
    {A : Type}
    (figure simulation fault : A → Prop)
    (exampleAct : A)
    (report : figure exampleAct)
    (allegedInclusion : ∀ a, figure a → simulation a)
    (blameless : ¬ fault exampleAct) :
    ¬ (∀ a, simulation a → fault a) := fun h => blameless (h exampleAct (allegedInclusion exampleAct report))

/-- II-II.111.1, arg. 2. The objector appeals to Jerome’s use of the term in the narratives of Jehu and David. The inference requires usefulness of an outcome to exclude fault in the act used to obtain it. -/
theorem the_appeal_to_jeromes_use_of_simulation_requires_that_usefulness_exclude_fault_in_the_same_respect
    {A : Type}
    (calledSimulation useful fault : A → Prop)
    (narratedAct : A)
    (term : calledSimulation narratedAct)
    (outcome : useful narratedAct)
    (incompatibility : ∀ a, useful a → ¬ fault a) :
    ¬ (∀ a, calledSimulation a → fault a) := fun h => incompatibility narratedAct outcome (h narratedAct term)

/-- II-II.111.1, arg. 3. The objector contrasts pretending good with pretending evil. Inferring an opposite evaluation requires feigning to reverse its moral value with the represented content. -/
theorem oppositeness_of_the_subject_matter_does_not_reverse_the_evaluation_of_feigning_without_a_further_rule
    {A : Type}
    (bad good : A → Prop)
    (showGood showEvil : A)
    (first : bad showGood)
    (reversal : bad showGood → good showEvil) :
    good showEvil := reversal first

/-- II-II.111.1, arg. 4. The objection cites Isaiah 3 on brazen publication of sin. Its inference requires bringing an omission of disclosure under the category of false assertion through signs. -/
theorem the_appeal_to_isaiah_identifies_omission_of_publication_with_an_act_of_simulation
    {A : Type}
    (omitsPublicity simulates blameworthy : A → Prop)
    (silence : A)
    (omitted : omitsPublicity silence)
    (classification : ∀ a, omitsPublicity a → simulates a)
    (allowedCase : ¬ blameworthy silence) :
    ¬ (∀ a, simulates a → blameworthy a) := fun h => allowedCase (h silence (classification silence omitted))

/-- II-II.111.1, s. c.. The contrary cites the Gloss on Isaiah 16 in a comparison between two evils. When the comparator is already wrong, the more serious member of the expressed moral comparison is also wrong. -/
theorem the_gloss_compares_feigned_holiness_with_an_acknowledged_fault
    {A : Type}
    (worse : A → A → Prop)
    (fault : A → Prop)
    (pretence openFault : A)
    (comparison : worse pretence openFault)
    (startingPoint : fault openFault)
    (ordering : ∀ a b, worse a b → fault b → fault a) :
    fault pretence := ordering pretence openFault comparison startingPoint

/-- II-II.111.1, ad 1. Aquinas cites Gregory and Augustine on Christ’s act in Luke 24 and Ambrose on Abraham. This instance formalizes the semantic step shared with the previous question. A figure can assert its intended meaning while leaving a surface reading unasserted. -/
theorem the_intended_meaning_of_an_enacted_figure_explains_how_ambroses_and_gregorys_readings_avoid_false_assertion
    {W T : Type}
    (figure : W)
    (spiritual surface : T)
    (intended : W → T)
    (asserted : W → T → Prop)
    (signification : intended figure = spiritual)
    (semantics : ∀ w t, asserted w t ↔ intended w = t)
    (distinct : spiritual ≠ surface) :
    asserted figure spiritual ∧ ¬ asserted figure surface := Aquinas.ScripturalTestimonyMoralObjectsAndConditionalPromisesDisputed.the_literal_sense_of_a_scriptural_figure_can_be_the_intended_spiritual_reality figure spiritual surface intended asserted signification semantics distinct

/-- II-II.111.1, ad 2. Aquinas reads David’s case figuratively. In Jehu’s case he distinguishes the zeal commended from the act under dispute. The formal inference uses only his stated attribution of the reward. -/
theorem a_persons_reward_for_zeal_does_not_establish_approval_of_every_deed_in_the_narrative
    {A : Type}
    (groundOfCommendation : A → Prop)
    (zeal deed : A)
    (namedGround : groundOfCommendation zeal)
    (restricted : ∀ a, groundOfCommendation a → a = zeal)
    (difference : deed ≠ zeal) :
    groundOfCommendation zeal ∧ ¬ groundOfCommendation deed := ⟨namedGround,fun h => difference (restricted deed h)⟩

/-- II-II.111.1, ad 3. Aquinas distinguishes what the misleading representation itself does from the kind of fault it portrays. The former can be present even when the latter is absent. -/
theorem the_fault_of_the_false_sign_and_the_fault_it_purports_to_exhibit_can_be_distinct
    {A F : Type}
    (incurs depicts : A → F → Prop)
    (act : A)
    (falseSign portrayed : F)
    (ownFault : incurs act falseSign)
    (appearance : depicts act portrayed)
    (absent : ¬ incurs act portrayed) :
    falseSign ≠ portrayed ∧ ¬ (∀ f, depicts act f → incurs act f) := ⟨fun h => absent (h ▸ ownFault),fun h => absent (h portrayed appearance)⟩

/-- II-II.111.1, ad 4. Aquinas distinguishes an omission from a false sign, and relates this to the possibility of avoiding scandal. The result concerns the logical difference between omission and false assertion in the case considered. -/
theorem omission_of_a_true_sign_is_distinct_from_positively_signifying_a_falsehood
    {A : Type}
    (makesFalseSign simulates omitsSign : A → Prop)
    (omission : A)
    (omitted : omitsSign omission)
    (noFalseSign : ¬ makesFalseSign omission)
    (criterion : ∀ a, simulates a → makesFalseSign a) :
    ∃ a, omitsSign a ∧ ¬ simulates a := ⟨omission, omitted, fun h => noFalseSign (criterion omission h)⟩

/-- II-II.111.2, arg. 1. The objector notes that alms may truly have been given in Matthew 6. The counterexample would defeat a definition of hypocrisy requiring the outward deed itself to have been fabricated. -/
theorem the_public_alms_in_matthew_can_be_a_real_deed_although_the_purpose_it_suggests_is_disputed
    {A : Type}
    (hypocritical didDeed : A → Prop)
    (alms : A)
    (gospel : hypocritical alms)
    (realGift : didDeed alms) :
    ¬ (∀ a, hypocritical a → ¬ didDeed a) := fun h => h alms gospel realGift

/-- II-II.111.2, arg. 2. The objector cites Gregory on a professed state and failure through weakness. If this is one case of a failure without hypocrisy, such failure is insufficient to prove hypocrisy. -/
theorem gregorys_case_of_weakness_challenges_an_inference_from_a_falling_short_to_hypocrisy
    {A : Type}
    (fallsShort hypocritical : A → Prop)
    (weak : A)
    (shortfall : fallsShort weak)
    (gregory : ¬ hypocritical weak) :
    ¬ (∀ a, fallsShort a → hypocritical a) := fun h => gregory (h weak shortfall)

/-- II-II.111.2, arg. 3. Matthew and Gregory are cited for the desire to be seen and the Gloss on Job for outward conduct. The objection would distinguish two phenomena on this basis only if the inner and outer descriptions exclude one another. -/
theorem the_objection_opposes_intention_to_action_by_taking_the_descriptions_as_exclusive
    {A : Type}
    (inward outward : A → Prop)
    (act : A)
    (inwardAim : inward act)
    (exclusive : ∀ a, inward a → ¬ outward a) :
    ¬ outward act := exclusive act inwardAim

/-- II-II.111.2, s. c.. Isidore describes the hypocrite as one who presents an outward goodness lacking within. The inference concerns that specified application of his Latin gloss. -/
theorem isidores_translation_supplies_an_instance_of_the_false_appearance_of_a_character
    {A : Type}
    (displaysGood possessesGood assumesFalsePersona : A → Prop)
    (caseOfIsidore : A)
    (outward : displaysGood caseOfIsidore)
    (inward : ¬ possessesGood caseOfIsidore)
    (gloss : ∀ a, displaysGood a → ¬ possessesGood a → assumesFalsePersona a) :
    assumesFalsePersona caseOfIsidore := gloss caseOfIsidore outward inward

/-- II-II.111.2, ad 1. The charge in Matthew 6 concerns the end of the act. The gift can be real while the apparent orientation to divine service differs from the actual desire for human acclaim. -/
theorem performance_of_a_genuine_alms_and_a_false_appearance_about_its_purpose_can_coincide
    {A E : Type}
    (performed : A → Prop)
    (professed actual : A → E)
    (alms : A)
    (service acclaim : E)
    (gift : performed alms)
    (appearance : professed alms = service)
    (aim : actual alms = acclaim)
    (distinct : service ≠ acclaim) :
    performed alms ∧ professed alms ≠ actual alms := ⟨gift,fun h => distinct (appearance.symm.trans (h.trans aim))⟩

/-- II-II.111.2, ad 2. Aquinas reads religious or clerical clothing as signifying the state that binds the wearer to certain works. The obligation can be real when weakness prevents its complete performance. -/
theorem a_profession_can_truthfully_signify_an_obligation_even_if_observance_later_falls_short
    {P : Type}
    (boundToWorks completePerformance professesState : P → Prop)
    (person : P)
    (entry : professesState person)
    (obligation : ∀ p, professesState p → boundToWorks p)
    (weakness : ¬ completePerformance person) :
    boundToWorks person ∧ ¬ (∀ p, boundToWorks p → completePerformance p) := ⟨obligation person entry,fun h => weakness (h person (obligation person entry))⟩

/-- II-II.111.2, ad 3. Aquinas identifies words and deeds as signs and the professed intention as what the sign presents. The falsehood arises from a mismatch between the indicated and the actual intention. -/
theorem the_outward_sign_and_the_inward_purpose_occupy_distinct_roles_in_the_same_case
    {S G : Type}
    (indicates : S → G)
    (actual : G)
    (sign : S)
    (apparent : G)
    (shown : indicates sign = apparent)
    (mismatch : apparent ≠ actual) :
    indicates sign ≠ actual := fun h => mismatch (shown.symm.trans h)

end Aquinas.SignsOfCharacterAndTheIntentionOfAProfessionDisputed
