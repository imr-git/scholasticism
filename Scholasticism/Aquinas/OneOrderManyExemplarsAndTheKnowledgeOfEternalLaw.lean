import Scholasticism.Aquinas.TheFirstTruthAndManyReflectedTruths
import Scholasticism.Aquinas.OneInteriorWordAndTheManyThingsItExpresses
import Scholasticism.Aquinas.ExemplarsAndTheOrderOfAWhole
import Scholasticism.Aquinas.LearningVirtueUnderLawAndTheActsProperToALawgiver

namespace Aquinas.OneOrderManyExemplarsAndTheKnowledgeOfEternalLaw

/-- I-II.93.1, arg. 1. The objection transfers the multiplicity of the proper accounts of creatures to the law. Its incompatibility depends on identifying each particular account with that single law. -/
theorem two_distinct_proper_exemplars_cannot_both_be_identical_to_a_single_rule
    {K : Type}
    (first second law : K)
    (distinct : first ≠ second) :
    ¬ (first = law ∧ second = law) := fun h => distinct (h.1.trans h.2.symm)

/-- I-II.93.1, ad 1. Aquinas refers back to the Prima account of ideas and adds the community of the end. The deduction exhibits different exemplars of two creatures and one end to which both are ordered. -/
theorem distinct_exemplars_of_particular_natures_can_order_their_effects_to_one_common_good
    {P K E : Type}
    (first second : P)
    (mode : P → K)
    (ideaOf : K → P → Prop)
    (means : P → K)
    (aim : P → E)
    (common : E)
    (difference : mode first ≠ mode second)
    (exemplar : ∀ x, ideaOf (mode x) x)
    (essence : means first = means second)
    (firstEnd : aim first = common)
    (secondEnd : aim second = common) :
    (∃ f g, f ≠ g ∧ ideaOf f first ∧ ideaOf g second) ∧ aim first = aim second := by
  have many := Aquinas.Prima.one_essence_can_be_considered_under_several_creaturely_modes_of_imitation P K first second mode ideaOf means difference exemplar essence
  exact ⟨many.2,firstEnd.trans secondEnd.symm⟩

/-- I-II.93.1, arg. 2. The objection treats expression by the personal Word as requiring personal predication of the law itself. The conclusion follows only on that transfer. -/
theorem identifying_an_essential_ratio_with_a_personal_word_requires_that_what_is_promulgated_in_the_word_share_its_personal_predication
    {K : Type}
    (law ratio word : K)
    (expressedBy : K → K → Prop)
    (personal : K → Prop)
    (publication : expressedBy law word)
    (wordhood : personal word)
    (transfer : ∀ x w, expressedBy x w → personal w → personal x)
    (essential : ¬ personal ratio) :
    law ≠ ratio := fun h => essential (h ▸ transfer law word publication wordhood)

/-- I-II.93.1, ad 2. The Prima account explains how distinct creaturely respects are conceived in one Word. Aquinas adds that the same expression extends to an essential content, eternal law. Naming the Word personally therefore fails to determine the category of every content expressed. -/
theorem one_personal_word_can_express_diverse_creatures_and_an_essential_rule_without_making_every_content_a_personal_name
    {P K : Type}
    (first second law : P)
    (word : K)
    (through knownIn : P → K → Prop)
    (exemplar respect : P → K)
    (personalContent : P → Prop)
    (things : first ≠ second)
    (works : through first word ∧ through second word)
    (art : ∀ x, through x word → exemplar x = word)
    (knowledge : ∀ x, through x word → knownIn x (exemplar x))
    (respects : respect first ≠ respect second)
    (promulgation : knownIn law word)
    (essentialRule : ¬ personalContent law) :
    (knownIn first word ∧ knownIn second word) ∧ knownIn law word ∧ ¬ (∀ p, knownIn p word → personalContent p) := by
  have contents := Aquinas.Prima.two_different_ideal_respects_can_terminate_in_one_word_as_divine_art P K first second word through knownIn exemplar respect things works art knowledge respects
  exact ⟨contents.2,promulgation,fun all => essentialRule (all law promulgation)⟩

/-- I-II.93.1, arg. 3. Augustine calls the law above our minds truth. The objector moves from different accounts of truth and reason to a difference in what they are in God. -/
theorem a_conceptual_difference_between_truth_and_reason_excludes_their_identity_as_a_reality_only_under_an_extra_premise
    {K : Type}
    (law truth reason : K)
    (differsInAccount : K → K → Prop)
    (augustine : law = truth)
    (differs : differsInAccount truth reason)
    (transfer : ∀ x y, differsInAccount x y → x ≠ y) :
    law ≠ reason := fun e => transfer truth reason differs (augustine.symm.trans e)

/-- I-II.93.1, ad 3. The Prima argument identifies divine understanding and being as one measure. A human opinion acquires truth through conformity to its object. The two directions of dependence block the transfer of a creature’s need for a standard to God. -/
theorem god_measures_a_created_intellect_even_where_a_created_judgment_receives_its_truth_from_what_is_judged
    {K : Type}
    (god being understanding mind fact : K)
    (measures : K → K → Prop)
    (identity : god = being)
    (intellect : being = understanding)
    (cause : ∀ x, x ≠ god → measures understanding x)
    (created : mind ≠ god)
    (reality : measures fact mind)
    (independent : ¬ measures fact god) :
    (measures god mind ∧ measures fact mind) ∧ ¬ (∀ x, measures x mind → measures x god) := by
  have first := Aquinas.Prima.identity_of_divine_being_and_understanding_yields_one_measure_for_every_created_being_and_knower K god being understanding mind measures identity intellect cause created
  exact ⟨⟨first.2.1,reality⟩,fun all => independent (all fact reality)⟩

/-- I-II.93.1, s. c.. The counterauthority identifies eternal law with the highest reason to which obedience is always due. Substitution instantiates the obligation at every time. -/
theorem augustines_unvarying_obligation_follows_the_identification_of_eternal_law_with_the_highest_reason
    {K T : Type}
    (law highest : K)
    (owesObedience : T → K → Prop)
    (augustine : law = highest)
    (always : ∀ t, owesObedience t highest) :
    ∀ t, owesObedience t law := fun t => augustine ▸ always t

/-- I-II.93.2, arg. 1. Paul’s statement about knowing the things of God is taken to exclude all created knowledge of the divine governing ratio. The objector’s extension requires collapsing every access into the one reserved mode. -/
theorem the_spirits_exclusive_knowledge_in_first_corinthians_challenges_created_knowledge_if_every_mode_of_knowing_is_treated_as_immediate
    {P : Type}
    (hearer spirit : P)
    (knows reachesDepth : P → Prop)
    (created : hearer ≠ spirit)
    (restriction : ∀ p, reachesDepth p → p = spirit)
    (collapse : ∀ p, knows p → reachesDepth p) :
    ¬ knows hearer := fun h => created (restriction hearer (collapse hearer h))

/-- I-II.93.2, ad 1. Romans 1 supplies the mode of access that First Corinthians did not exclude. Taking the created effect as a sign, the argument establishes mediated knowledge while immediate access remains absent. -/
theorem created_effects_can_manifest_something_of_god_to_a_person_who_lacks_direct_knowledge_of_the_divine_depths
    {P E : Type}
    (reader : P)
    (effect : E)
    (perceives manifests : P → E → Prop)
    (knowsThroughEffect directlyKnows : P → Prop)
    (visible : perceives reader effect)
    (sign : ∀ p e, perceives p e → manifests p e)
    (cognition : ∀ p e, manifests p e → knowsThroughEffect p)
    (limitation : ¬ directlyKnows reader) :
    (knowsThroughEffect reader ∧ ¬ directlyKnows reader) ∧ ¬ (∀ p, knowsThroughEffect p → directlyKnows p) := by
  have h := cognition reader effect (sign reader effect visible)
  exact ⟨⟨h,limitation⟩,fun all => limitation (all reader h)⟩

/-- I-II.93.2, arg. 2. The objection converts the extent of the object known into an exhaustive requirement on the subject’s knowledge. -/
theorem ignorance_of_one_part_of_the_world_order_excludes_knowledge_of_the_law_only_if_every_knower_must_grasp_every_part
    {P E : Type}
    (learner : P)
    (hidden : E)
    (knowsLaw : P → Prop)
    (understands : P → E → Prop)
    (gap : ¬ understands learner hidden)
    (exhaustive : ∀ p, knowsLaw p → ∀ e, understands p e) :
    ¬ knowsLaw learner := fun h => gap (exhaustive learner h hidden)

/-- I-II.93.2, ad 2. The reply appeals to the limited manifestation of an infinite order. A truth known via an effect is sufficient for participatory knowledge. One unrevealed aspect suffices to defeat the inference to comprehension. -/
theorem knowing_a_rule_from_its_manifest_effects_can_leave_part_of_the_order_it_directs_uncomprehended
    {P E : Type}
    (learner : P)
    (visible hidden : E)
    (knows : P → E → Prop)
    (participates graspsAll : P → Prop)
    (effect : knows learner visible)
    (share : ∀ p, knows p visible → participates p)
    (unmanifest : ¬ knows learner hidden)
    (exhaustive : ∀ p, graspsAll p → knows p hidden) :
    (participates learner ∧ ¬ graspsAll learner) ∧ visible ≠ hidden := by
  exact ⟨⟨share learner effect,fun h => unmanifest (exhaustive learner h)⟩,fun e => unmanifest (e ▸ effect)⟩

/-- I-II.93.2, arg. 3. Augustine denies jurisdiction over the norm and Aristotle connects knowledge with judging well. The objection needs one sense of judgment for both statements. -/
theorem the_prohibition_on_judging_eternal_law_implies_ignorance_only_if_the_judgment_tied_to_knowledge_is_the_prohibited_judgment
    {P : Type}
    (subject : P)
    (knows judges : P → Prop)
    (augustine : ¬ judges subject)
    (aristotle : ∀ p, knows p → judges p) :
    ¬ knows subject := fun h => augustine (aristotle subject h)

/-- I-II.93.2, ad 3. Aquinas interprets Job 12:11’s ear and palate as examples of a cognitive power distinguishing its object. A practical jurisdiction over the law would require superiority to the norm. A subject can exercise discrimination without that superiority. -/
theorem discriminating_whether_a_statement_is_true_does_not_put_the_knower_in_a_position_to_revise_the_standard
    {P : Type}
    (subject : P)
    (knows discerns superior revises : P → Prop)
    (cognition : knows subject)
    (judgment : ∀ p, knows p → discerns p)
    (rank : ¬ superior subject)
    (competence : ∀ p, revises p → superior p) :
    (discerns subject ∧ ¬ revises subject) ∧ ¬ (∀ p, discerns p → revises p) := by
  have d := judgment subject cognition
  have n := fun r => rank (competence subject r)
  exact ⟨⟨d,n⟩,fun all => n (all subject d)⟩

/-- I-II.93.2, s. c.. Augustine says a notion of eternal law is impressed in us. This gives the counterauthority’s positive cognitive claim, with the mode limited to reception of an impressed notion. -/
theorem augustines_impressed_notion_supplies_a_mode_of_knowledge_for_the_person_in_whom_it_is_present
    {P : Type}
    (learner : P)
    (carriesNotion recognizesRule : P → Prop)
    (impression : carriesNotion learner)
    (significance : ∀ p, carriesNotion p → recognizesRule p) :
    recognizesRule learner := significance learner impression

/-- I-II.93.3, arg. 1. Romans 8 supplies resistance to the law. The objection uses the title law of the members and treats contrariety as excluding derivation without distinguishing the respect of each. -/
theorem the_disordered_impulse_yields_a_counterexample_to_derivation_if_its_resistance_to_god_is_the_respect_under_which_it_is_called_law
    {K : Type}
    (impulse : K)
    (calledLaw contrary derived : K → Prop)
    (title : calledLaw impulse)
    (flesh : contrary impulse)
    (excludes : ∀ x, contrary x → ¬ derived x) :
    ¬ (∀ x, calledLaw x → derived x) := fun all => excludes impulse flesh (all impulse title)

/-- I-II.93.3, ad 1. Aquinas expressly reuses I–II.91.6. Penal derivation concerns the origin of the condition, while opposition to reason deprives its elicited inclination of normative direction. -/
theorem the_fomes_derives_from_eternal_justice_as_a_penalty_while_its_inclination_against_reason_cannot_supply_a_rule_for_action
    {I : Type}
    (fomes : I)
    (oppositional rational penal named derivedAsPenalty : I → Prop)
    (disorder : oppositional fomes)
    (origin : penal fomes)
    (norm : ∀ x, rational x → ¬ oppositional x)
    (naming : ∀ x, penal x → named x)
    (justice : ∀ x, penal x → derivedAsPenalty x) :
    (derivedAsPenalty fomes ∧ named fomes ∧ ¬ rational fomes) ∧ ¬ (∀ x, derivedAsPenalty x → rational x) := by
  have distinction := Aquinas.RevealedDirectionTheTwoTestamentsAndTheLawOfTheMembers.the_penal_origin_of_the_fomes_can_explain_its_name_as_law_without_giving_its_disordered_inclination_directive_authority fomes oppositional rational penal named disorder origin norm naming
  have derivation := justice fomes origin
  exact ⟨⟨derivation,distinction.1⟩,fun all => distinction.1.2 (all fomes derivation)⟩

/-- I-II.93.3, arg. 2. Isaiah 10 witnesses an enactment condemned for injustice. If derivation from eternal justice rules out injustice in the same respect, the named instance refutes an unrestricted universal. -/
theorem isaiahs_indictment_of_an_unjust_statute_excludes_unqualified_derivation_of_everything_called_law_from_justice
    {N : Type}
    (statute : N)
    (calledLaw unjust derivedAsJust : N → Prop)
    (isaiah : calledLaw statute ∧ unjust statute)
    (justice : ∀ n, derivedAsJust n → ¬ unjust n) :
    ¬ (∀ n, calledLaw n → derivedAsJust n) := fun all => justice statute (all statute isaiah.1) isaiah.2

/-- I-II.93.3, ad 2. Romans 13 supports the origin of public power. Aquinas distinguishes that power from the injustice of a particular use. The counterexample preserves institutional likeness while refuting its sufficiency for rectitude. -/
theorem an_unjust_enactment_can_retain_the_likeness_conferred_by_public_office_while_lacking_the_rectitude_required_of_law
    {N P : Type}
    (statute : N)
    (ruler : P)
    (issues : P → N → Prop)
    (holdsOffice : P → Prop)
    (resemblesLaw deviates rightlyOrders : N → Prop)
    (act : issues ruler statute)
    (authority : holdsOffice ruler)
    (orderOfPower : ∀ p n, holdsOffice p → issues p n → resemblesLaw n)
    (injustice : deviates statute)
    (measure : ∀ n, rightlyOrders n → ¬ deviates n) :
    (resemblesLaw statute ∧ ¬ rightlyOrders statute) ∧ ¬ (∀ n, resemblesLaw n → rightlyOrders n) := by
  have h := orderOfPower ruler statute authority act
  have n := fun r => measure statute r injustice
  exact ⟨⟨h,n⟩,fun all => n (all statute h)⟩

/-- I-II.93.3, arg. 3. Augustine admits a civil law can rightly leave a deed unpunished while providence still judges it. The counterexample refutes exact identity of the two jurisdictions’ sanctions. That identity would need a further premise to be required for derivation. -/
theorem a_civil_law_that_leaves_a_fault_unpunished_cannot_duplicate_every_consequence_of_providence
    {A : Type}
    (deed : A)
    (civilSanction providentialJudgment : A → Prop)
    (tolerated : ¬ civilSanction deed)
    (providence : providentialJudgment deed) :
    ¬ (∀ a, providentialJudgment a → civilSanction a) := fun all => tolerated (all deed providence)

/-- I-II.93.3, ad 3. Aquinas considers the legislator’s incapacity to regulate every wrong. The higher rule can prescribe this limited intervention. Approval of something reprobated by the higher rule would be a different claim. -/
theorem civil_toleration_from_limited_competence_can_fulfill_a_higher_order_without_approving_the_deed_tolerated
    {A : Type}
    (deed : A)
    (civilCompetence intervenes approves reprobated conforms : A → Prop)
    (limit : ¬ civilCompetence deed)
    (jurisdiction : ∀ a, intervenes a → civilCompetence a)
    (wrong : reprobated deed)
    (noEndorsement : ∀ a, reprobated a → ¬ approves a)
    (higherOrder : ∀ a, ¬ civilCompetence a → ¬ intervenes a → conforms a) :
    (¬ intervenes deed ∧ conforms deed ∧ ¬ approves deed) ∧ ¬ (∀ a, ¬ intervenes a → approves a) := by
  have absence := fun i => limit (jurisdiction deed i)
  have refusal := noEndorsement deed wrong
  exact ⟨⟨absence,higherOrder deed limit absence,refusal⟩,fun all => refusal (all deed absence)⟩

/-- I-II.93.3, s. c.. Proverbs 8 explicitly describes the decrees as just. Aquinas identifies divine wisdom in its directive role with eternal law. The transfer preserves the restriction to just decrees. -/
theorem the_wisdom_speaking_in_proverbs_supplies_the_source_of_just_decrees_by_legislators
    {N K : Type}
    (statute : N)
    (wisdom law : K)
    (just : N → Prop)
    (authorizedBy : N → K → Prop)
    (decree : just statute)
    (proverbs : ∀ n, just n → authorizedBy n wisdom)
    (directiveWisdom : wisdom = law) :
    authorizedBy statute law := directiveWisdom ▸ proverbs statute decree

end Aquinas.OneOrderManyExemplarsAndTheKnowledgeOfEternalLaw
