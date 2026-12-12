import Scholasticism.Aquinas.CharityAndLoving
import Scholasticism.Aquinas.MoralOldPrecepts
import Scholasticism.Aquinas.ThePromiseToAbrahamTheScopeOfTheLawAndItsTime

namespace Aquinas.OneEndMoralInstructionAndDeterminationsOfWorship

/-- I-II.99.1, arg. 1. The objection transfers the unity of the binding ordinance as a whole to the number of its prescriptions. -/
theorem one_law_implies_one_prescription_only_if_all_precepts_of_a_single_law_must_be_identical
    {P L : Type}
    (first second : P)
    (enactment : L)
    (belongsTo : P → L)
    (one : belongsTo first = enactment ∧ belongsTo second = enactment)
    (transfer : ∀ x y, belongsTo x = belongsTo y → x = y) :
    first = second := transfer first second (one.1.trans one.2.symm)

/-- I-II.99.1, ad 1. Aquinas illustrates the unity of the Law by building one house through distinct operations. Two distinct operations that serve that house refute the transfer from one end to one operation. -/
theorem the_house_builders_art_supplies_one_end_for_different_tasks_without_collapsing_them_into_one_prescription
    {A E : Type}
    (first second : A)
    (house : E)
    (goal : A → E)
    (different : first ≠ second)
    (common : goal first = house ∧ goal second = house) :
    (goal first = goal second ∧ first ≠ second) ∧ ¬ (∀ a b, goal a = goal b → a = b) := by
  have same := common.1.trans common.2.symm
  exact ⟨⟨same,different⟩,Aquinas.MoralOldPrecepts.many_prescriptions_can_be_unified_by_one_end goal first second different same⟩

/-- I-II.99.1, arg. 2. The objection appeals to Romans 13:9. Its inference replaces a relation between a particular command and its summary with their identity. -/
theorem recapitulating_many_commands_in_neighbor_love_yields_only_one_command_if_recapitulation_is_identity
    {P : Type}
    (first second love : P)
    (summedIn : P → P → Prop)
    (paul : summedIn first love ∧ summedIn second love)
    (identityRule : ∀ p q, summedIn p q → p = q) :
    first = second := (identityRule first love paul.1).trans (identityRule second love paul.2).symm

/-- I-II.99.1, ad 2. Romans 13 and 1 Timothy 1 speak of love as the end. Aquinas interprets the neighbor in relation to God. The earlier account of two objects of charity supplies both loves in the qualified act, preserving the qualification that the neighbor is loved for God. -/
theorem loving_a_neighbor_for_gods_sake_can_fulfil_the_twofold_end_named_in_the_gospel_and_recapitulated_by_paul
    {P : Type}
    (worshipper : P)
    (lovesForGod lovesGod lovesNeighbor fulfilsEnd : P → Prop)
    (neighborLove : lovesForGod worshipper)
    (ground : ∀ p, lovesForGod p → lovesGod p)
    (direction : ∀ p, lovesForGod p → lovesNeighbor p)
    (twoCommands : ∀ p, lovesGod p → lovesNeighbor p → fulfilsEnd p) :
    (lovesGod worshipper ∧ lovesNeighbor worshipper) ∧ fulfilsEnd worshipper := by
  have h := Aquinas.CharityAndLoving.love_of_neighbor_for_gods_sake_executes_the_command_of_divine_love lovesForGod lovesGod lovesNeighbor worshipper neighborLove ground direction
  exact ⟨h,twoCommands worshipper h.1 h.2⟩

/-- I-II.99.1, arg. 3. Matthew 7:12 says this is the Law and the Prophets. To count only one command from that phrase requires every directive to be identical with the rule that explains its ordering. -/
theorem treating_the_golden_rule_as_an_exhaustive_identity_makes_each_directive_of_the_law_and_prophets_one_and_the_same
    {P : Type}
    (rule : P)
    (ofLaw expressedByRule : P → Prop)
    (summary : ∀ p, ofLaw p → expressedByRule p)
    (uniqueness : ∀ p, expressedByRule p → p = rule) :
    ∀ p q, ofLaw p → ofLaw q → p = q := fun p q hp hq => (uniqueness p (summary p hp)).trans (uniqueness q (summary q hq)).symm

/-- I-II.99.1, ad 3. Aquinas takes the Golden Rule as an explanation of loving one’s neighbor as oneself. Aristotle’s comparison with friendship toward oneself supplies the underlying measure of the application. -/
theorem the_golden_rule_can_make_the_measure_of_neighbor_love_explicit_in_a_concrete_act
    {A : Type}
    (deed : A)
    (reasonablyWillsForSelf owesNeighbor doesForNeighbor : A → Prop)
    (desire : reasonablyWillsForSelf deed)
    (comparison : ∀ a, reasonablyWillsForSelf a → owesNeighbor a)
    (compliance : ∀ a, owesNeighbor a → doesForNeighbor a) :
    owesNeighbor deed ∧ doesForNeighbor deed := by
  have h := comparison deed desire
  exact ⟨h,compliance deed h⟩

/-- I-II.99.1, s. c.. The argument needs the gloss’s identification of the law mentioned in Ephesians 2:15 with the Mosaic Law. The plural is treated as evidence for multiple prescriptions within that referent. -/
theorem reading_ephesians_as_referring_to_the_mosaic_enactment_gives_the_plurality_of_commands_a_specific_referent
    {L P : Type}
    (referent mosaic : L)
    (contains : L → P → Prop)
    (first second : P)
    (gloss : referent = mosaic)
    (plural : contains referent first ∧ contains referent second)
    (difference : first ≠ second) :
    ∃ p q, contains mosaic p ∧ contains mosaic q ∧ p ≠ q := ⟨first,second,gloss ▸ plural.1,gloss ▸ plural.2,difference⟩

/-- I-II.99.2, arg. 1. The objection treats the difference of the laws as complete disjointness of their contents. -/
theorem distinguishing_natural_and_mosaic_law_excludes_all_shared_moral_precepts_only_on_a_disjointness_premise
    {P : Type}
    (natural mosaic moral : P → Prop)
    (character : ∀ p, moral p → natural p)
    (disjoint : ∀ p, natural p → ¬ mosaic p) :
    ∀ p, moral p → ¬ mosaic p := fun p h => disjoint p (character p h)

/-- I-II.99.2, ad 1. For Aquinas the divine law presupposes natural law and adds to it as grace presupposes nature. One common duty and one additional observance establish both the overlap and the difference. -/
theorem adding_a_positive_observance_to_a_natural_precept_yields_distinct_bodies_of_law_with_an_actual_overlap
    {P : Type}
    (duty rite : P)
    (natural mosaic : P → Prop)
    (prior : natural duty)
    (included : ∀ p, natural p → mosaic p)
    (addition : mosaic rite ∧ ¬ natural rite) :
    (∃ p, natural p ∧ mosaic p) ∧ (∃ p, mosaic p ∧ ¬ natural p) ∧ ¬ (∀ p, mosaic p ↔ natural p) := ⟨⟨duty,prior,included duty prior⟩,⟨rite,addition⟩,fun all => addition.2 ((all rite).1 addition.1)⟩

/-- I-II.99.2, arg. 2. The objection takes faith as a model of the exclusive range of divine assistance. The reply distinguishes exceeding a faculty from removing impediments to its exercise. -/
theorem the_sufficiency_of_reason_for_moral_precepts_excludes_revealed_instruction_only_if_help_is_reserved_to_what_lies_beyond_reason
    {P : Type}
    (moral reasonCanReach revealed : P → Prop)
    (natural : ∀ p, moral p → reasonCanReach p)
    (reserve : ∀ p, revealed p → ¬ reasonCanReach p) :
    ∀ p, moral p → ¬ revealed p := fun p hm h => reserve p h (natural p hm)

/-- I-II.99.2, ad 2. Habitual sin can obscure a particular judgment. Other moral conclusions require inquiry or instruction even at the level of their general formulation. The proof identifies two points at which help can be needed. -/
theorem a_person_can_know_the_universal_principle_and_still_need_revealed_instruction_to_recognize_its_particular_application
    {P : Type}
    (general caseJudgment conclusion : P)
    (grasped recoverableByInstruction : P → Prop)
    (principle : grasped general)
    (failures : ¬ grasped caseJudgment ∧ ¬ grasped conclusion)
    (teaching : recoverableByInstruction caseJudgment ∧ recoverableByInstruction conclusion) :
    grasped general ∧ (recoverableByInstruction caseJudgment ∧ ¬ grasped caseJudgment) ∧ (recoverableByInstruction conclusion ∧ ¬ grasped conclusion) := ⟨principle,⟨teaching.1,failures.1⟩,teaching.2,failures.2⟩

/-- I-II.99.2, arg. 3. The objector places Psalm 118:93 beside 2 Corinthians 3:6 and assumes the predicates exclude each other in the same respect. -/
theorem treating_the_psalms_life_giving_justifications_as_incompatible_with_every_sense_of_the_killing_letter_would_exclude_moral_commands
    {P : Type}
    (moral partOfLetter givesLife kills : P → Prop)
    (psalm : ∀ p, moral p → givesLife p)
    (paul : ∀ p, partOfLetter p → kills p)
    (exclusion : ∀ p, givesLife p → ¬ kills p) :
    ∀ p, moral p → ¬ partOfLetter p := fun p hm hp => exclusion p (psalm p hm) (paul p hp)

/-- I-II.99.2, ad 3. Augustine explicitly treats the prohibition of coveting among the moral commands. As in Romans 7, the agent of sin and the letter supplying occasion differ. The text’s insufficiency to confer grace explains the description of the killing letter. -/
theorem the_moral_command_against_coveting_can_increase_the_gravity_of_transgression_without_causing_the_sin_or_giving_the_grace_of_fulfilment
    {X : Type}
    (sin command : X)
    (takesOccasion : X → X → Prop)
    (prohibits efficientlyCauses aggravatesBreach givesGrace : X → Prop)
    (paul : takesOccasion sin command)
    (precept : prohibits command)
    (gravity : ∀ x, prohibits x → aggravatesBreach x)
    (assignment : efficientlyCauses sin ∧ ¬ efficientlyCauses command)
    (unaided : ¬ givesGrace command) :
    (aggravatesBreach command ∧ ¬ efficientlyCauses command ∧ ¬ givesGrace command) ∧ sin ≠ command := by
  have h := Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers.sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command sin command takesOccasion prohibits efficientlyCauses aggravatesBreach paul precept gravity assignment
  exact ⟨⟨h.1.2.1,h.1.2.2,unaided⟩,h.2⟩

/-- I-II.99.2, s. c.. Sirach 17 associates discipline with the law of life. Aquinas takes discipline in the sense supplied by the gloss on Hebrews 12, the formation of conduct through difficult things. That interpretive bridge gives the inference its moral content. -/
theorem the_gloss_on_the_discipline_of_hebrews_yields_a_moral_reading_of_the_instruction_given_with_the_law_in_sirach
    {L : Type}
    (law : L)
    (instruction discipline formsConduct : L → Prop)
    (sirach : instruction law ∧ discipline law)
    (gloss : ∀ x, discipline x → formsConduct x) :
    ∃ x, instruction x ∧ formsConduct x := ⟨law,sirach.1,gloss law sirach.2⟩

/-- I-II.99.3, arg. 1. The objector moves from the moral character of all deliberate conduct to a technical classification of every prescription. The further exclusion of ceremonial determination is explicit. -/
theorem classifying_all_directed_actions_as_moral_in_the_broad_sense_rules_out_ceremonial_precepts_only_on_an_exclusivity_assumption
    {P : Type}
    (concernsHuman broadlyMoral ceremonial : P → Prop)
    (acts : ∀ p, concernsHuman p → broadlyMoral p)
    (exclusion : ∀ p, broadlyMoral p → ¬ ceremonial p) :
    ∀ p, concernsHuman p → ¬ ceremonial p := fun p h => exclusion p (acts p h)

/-- I-II.99.3, ad 1. Worship includes human acts. Their legislative direction is therefore consistent with the article’s broad characterization of the acts of a human subject. -/
theorem a_prescription_directing_outward_worship_can_belong_to_a_law_directing_human_actions
    {A : Type}
    (rite : A)
    (actOfWorship humanAct directed : A → Prop)
    (cult : actOfWorship rite)
    (extension : ∀ a, actOfWorship a → humanAct a)
    (precept : directed rite) :
    (humanAct rite ∧ directed rite) ∧ ¬ (∀ a, actOfWorship a → ¬ directed a) := ⟨⟨extension rite cult,precept⟩,fun all => all rite cult precept⟩

/-- I-II.99.3, arg. 2. Cicero’s definition of religion makes worship an act of virtue. The objector then treats the moral direction of a virtue and all determinations of its exercise as the same kind of prescription. -/
theorem ciceros_placement_of_cult_under_the_virtue_of_religion_would_exclude_a_ceremonial_class_only_if_all_regulations_of_a_virtue_shared_one_description
    {A : Type}
    (offering : A)
    (worship virtuous moralOnly : A → Prop)
    (cult : worship offering)
    (cicero : ∀ a, worship a → virtuous a)
    (assimilation : ∀ a, virtuous a → moralOnly a) :
    moralOnly offering := assimilation offering (cicero offering cult)

/-- I-II.99.3, ad 2. Aquinas distinguishes worship as required by natural reason from specified offerings as matters of positive divine institution. The earlier proof about alternative determinations supplies the non-deductive relation to the natural duty. -/
theorem a_ceremonial_determination_can_particularize_worship_while_the_natural_duty_to_worship_remains_moral
    {P : Type}
    (offering : P)
    (determines derived deduced outward ceremonial : P → Prop)
    (selection : determines offering)
    (specification : ∀ p, determines p → derived p)
    (openChoice : ¬ deduced offering)
    (rite : ∀ p, determines p → outward p)
    (classification : ∀ p, determines p → outward p → ceremonial p) :
    (derived offering ∧ ¬ deduced offering) ∧ ceremonial offering := by
  have order := Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification.a_positive_determination_can_derive_its_range_of_options_from_the_natural_rule_without_itself_being_a_deduction_from_that_rule offering determines derived deduced selection specification openChoice
  exact ⟨order.1,Aquinas.MoralOldPrecepts.ceremonial_precept_determines_worship determines outward ceremonial offering selection rite classification⟩

/-- I-II.99.3, arg. 3. Augustine’s account of verbal signs gives them priority. The objection adds the premise that priority entails sufficiency for every purpose of figurative instruction. -/
theorem the_primacy_of_words_among_signs_excludes_enacted_figures_only_if_the_best_verbal_sign_makes_every_visible_aid_redundant
    {S : Type}
    (visible word : S)
    (moreGeneral : S → S → Prop)
    (contributes : S → Prop)
    (priority : moreGeneral word visible)
    (exclusive : ∀ a b, moreGeneral a b → ¬ contributes b) :
    ¬ contributes visible := exclusive word visible priority

/-- I-II.99.3, ad 3. On Dionysius’s account of sensible figures, presentation to sight can move the mind differently from a spoken metaphor. Such a difference can justify the use of a rite even where words already signify its content. -/
theorem visible_enactment_can_add_a_mode_of_instruction_to_the_verbal_expression_of_the_same_sensible_likeness
    {S M : Type}
    (speech rite : S)
    (image : M)
    (signifies : S → M → Prop)
    (offeredToSight : S → Prop)
    (likeness : signifies speech image ∧ signifies rite image)
    (modes : ¬ offeredToSight speech ∧ offeredToSight rite) :
    (signifies speech image ∧ signifies rite image) ∧ speech ≠ rite ∧ ¬ (∀ s, signifies s image → ¬ offeredToSight s) := ⟨likeness,fun e => modes.1 (e.symm ▸ modes.2),fun all => all rite likeness.2 modes.2⟩

/-- I-II.99.3, s. c.. Aquinas reads Deuteronomy 4:13–14 as distinguishing the Decalogue and the charge given to Moses to teach ceremonies and judgments. The criterion of a further charge is explicitly assumed. -/
theorem deuteronomys_additional_charge_to_teach_ceremonies_extends_beyond_the_moral_words_of_the_two_tablets
    {P : Type}
    (command rite : P)
    (onTablets moral taughtAdditionally : P → Prop)
    (words : onTablets command)
    (moralWords : ∀ p, onTablets p → moral p)
    (charge : taughtAdditionally rite)
    (additional : ∀ p, taughtAdditionally p → ¬ onTablets p) :
    (moral command ∧ taughtAdditionally rite) ∧ command ≠ rite := by
  have n := additional rite charge
  exact ⟨⟨moralWords command words,charge⟩,fun e => n (e ▸ words)⟩

end Aquinas.OneEndMoralInstructionAndDeterminationsOfWorship
