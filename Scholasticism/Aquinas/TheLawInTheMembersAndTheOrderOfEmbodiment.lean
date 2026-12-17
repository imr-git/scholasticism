import Scholasticism.Aquinas.OriginImitationAndTheCommonNature
import Scholasticism.Aquinas.MoralOriginalSubject
import Scholasticism.Aquinas.EqualLossOfJusticeAndUnequalStrengthOfDesire

namespace Aquinas.TheLawInTheMembersAndTheOrderOfEmbodiment

/-- I-II.83.1, arg. 1. The objection takes the felt resistance in Romans 7:23 as indicating the primary subject of inherited fault. -/
theorem pauls_law_in_the_members_implies_a_bodily_subject_of_fault_only_if_the_site_of_resistance_is_also_the_site_of_liability
    {B : Type}
    (flesh : B)
    (resists rooted thereIsFault : B → Prop)
    (paul : resists flesh)
    (location : ∀ b, resists b → rooted b)
    (identification : ∀ b, rooted b → thereIsFault b) :
    thereIsFault flesh := identification _ (location _ paul)

/-- I-II.83.1, ad 1. The corrected reading of the Eighty-Three Questions allows the spiritual person already under grace to speak these words. The earlier distinction between a persisting inclination and released liability gives a witness under this reading. -/
theorem augustines_later_reading_of_romans_seven_allows_a_redeemed_person_to_speak_of_a_law_in_the_members_without_renewed_liability
    {C : Type}
    (deed inclination : C)
    (active liable experiencedByRedeemed : C → Prop)
    (ended : ¬ active deed)
    (unforgiven : liable deed)
    (continues : active inclination)
    (remission : ¬ liable inclination)
    (application : ∀ x, active x → ¬ liable x → experiencedByRedeemed x) :
    (∃ x, experiencedByRedeemed x ∧ active x ∧ ¬ liable x) ∧ ¬ (∀ x, active x ↔ liable x) := by
  have r := Aquinas.TheLiabilityOfConcupiscenceAndTheOrderOfThePowers.augustines_release_of_liability_while_weakness_remains_limits_the_identity_language_of_the_counterauthority deed inclination active liable ended unforgiven continues remission
  obtain ⟨w,h,n⟩ := r.1
  exact ⟨⟨w,application _ h n,h,n⟩,r.2.2⟩

/-- I-II.83.1, arg. 2. The objector moves from a principal cause of heat to the transmitting condition of the soul without distinguishing forms of causation. -/
theorem the_rule_illustrated_by_fire_and_heated_water_would_assign_the_principal_place_of_fault_to_the_flesh_if_every_contributing_cause_obeyed_it
    {E : Type}
    (fire water flesh soul : E)
    (causes exceeds : E → E → Prop)
    (heat : causes fire water)
    (generation : causes flesh soul)
    (extension : ∀ x y, causes x y → exceeds x y) :
    exceeds fire water ∧ exceeds flesh soul := ⟨extension _ _ heat,extension _ _ generation⟩

/-- I-II.83.1, ad 2. Aquinas restricts the cause-priority rule to principal agency and distinguishes Adam’s actual fault from instrumental transmission. -/
theorem an_instrument_that_transmits_an_effect_need_not_possess_the_perfection_of_the_principal_cause_more_fully_than_its_recipient
    {E : Type}
    (adam seed child : E)
    (actsAsInstrument principal exceeds : E → E → Prop)
    (instrument : actsAsInstrument seed child)
    (source : principal adam child)
    (distinction : ¬ principal seed child)
    (measure : ∀ x y, principal x y → exceeds x y) :
    (exceeds adam child ∧ ¬ principal seed child) ∧ ¬ (∀ x y, actsAsInstrument x y → principal x y) := ⟨⟨measure _ _ source,distinction⟩,fun all => distinction (all _ _ instrument)⟩

/-- I-II.83.1, arg. 3. The objection supposes that each subject of inherited disorder must itself have existed in Adam by seminal efficacy. -/
theorem limiting_inheritance_to_what_was_seminally_present_would_exclude_the_soul_only_if_such_presence_were_required_of_the_subject_itself
    {S : Type}
    (flesh soul : S)
    (seminis bears : S → Prop)
    (bodily : seminis flesh)
    (rational : ¬ seminis soul)
    (requirement : ∀ p, bears p → seminis p) :
    seminis flesh ∧ ¬ bears soul := ⟨bodily,fun b => rational (requirement _ b)⟩

/-- I-II.83.1, ad 3. Aquinas reuses his answer to question 81: bodily generation disposes, whereas the generative cause does not itself produce the rational soul. -/
theorem the_preparation_of_matter_for_the_rational_soul_distinguishes_dispositive_ancestry_from_direct_production_of_the_soul
    {C P : Type}
    (origin : C)
    (child : P)
    (generates prepares directlyProduces : C → P → Prop)
    (receives : P → Prop)
    (generation : generates origin child)
    (disposition : ∀ c p, generates c p → prepares c p)
    (creation : ¬ directlyProduces origin child)
    (communication : ∀ c p, generates c p → prepares c p → receives p) :
    (prepares origin child ∧ ¬ directlyProduces origin child) ∧ ¬ (∀ c p, prepares c p → directlyProduces c p) := by
  have r := Aquinas.OriginImitationAndTheCommonNature.a_moving_cause_can_dispose_toward_a_rational_soul_without_producing_that_soul origin child generates prepares directlyProduces receives generation disposition creation communication
  exact ⟨⟨r.2.1,creation⟩,r.2.2⟩

/-- I-II.83.1, arg. 4. The objection identifies the source of the soul’s existence with the source of every state the soul has at the moment of its embodiment. -/
theorem the_creation_objection_requires_the_fault_of_a_created_soul_to_be_attributable_to_its_creator_by_the_same_explanation_as_its_existence
    {A S : Type}
    (creator : A)
    (soul : S)
    (creates causesDefect : A → S → Prop)
    (affected : S → Prop)
    (origin : creates creator soul)
    (condition : affected soul)
    (transfer : ∀ a s, creates a s → affected s → causesDefect a s) :
    causesDefect creator soul := transfer _ _ origin condition

/-- I-II.83.1, ad 4. Creation concerns the relation to God as creator. Infusion names both the giver and the body to which the soul is united. The Master’s distinction between instituting the union and instituting the disorder supplies an instance. -/
theorem the_distinction_of_what_was_created_from_what_was_acquired_survives_the_union_of_the_soul_with_a_body_of_the_affected_nature
    {F : Type}
    (union fault : F)
    (instituted continued disordered joinedWith : F → Prop)
    (constitution : instituted union)
    (preserves : ∀ x, instituted x → continued x)
    (originalGood : ∀ x, instituted x → ¬ disordered x)
    (acquired : disordered fault)
    (recipient : joinedWith fault) :
    (continued union ∧ joinedWith fault ∧ ¬ instituted fault) ∧ ¬ (∀ x, joinedWith x → instituted x) := by
  have r := Lombard.continuing_to_create_a_human_nature_does_not_make_its_acquired_fault_part_of_the_original_institution union fault instituted continued disordered constitution preserves originalGood acquired
  exact ⟨⟨r.1,recipient,r.2.1⟩,fun all => r.2.1 (all _ recipient)⟩

/-- I-II.83.1, arg. 5. The objection about putting precious liquid into a damaged vessel questions the further act of placement. Hugh makes this logical distinction in discussing the foreseen condition of a soul joined to a body. -/
theorem the_precious_liquid_objection_raises_a_question_about_foreseen_placement_even_after_the_origin_of_the_fault_has_been_distinguished_from_creation
    {A : Type}
    (embody : A)
    (createsFault joinsForeknown passesOrigin satisfiesBoth : A → Prop)
    (clean : ¬ createsFault embody)
    (placement : joinsForeknown embody)
    (originTest : ∀ a, passesOrigin a ↔ ¬ createsFault a)
    (both : ∀ a, satisfiesBoth a ↔ (¬ createsFault a ∧ ¬ joinsForeknown a)) :
    (passesOrigin embody ∧ ¬ satisfiesBoth embody) ∧ ¬ (∀ a, passesOrigin a → satisfiesBoth a) := Lombard.hughs_question_about_placing_the_soul_where_a_defect_will_arise_survives_the_denial_of_creating_the_defect embody createsFault joinsForeknown passesOrigin satisfiesBoth clean placement originTest both

/-- I-II.83.1, ad 5. Aquinas prefers the common order of embodied nature, says the individual soul begins to be in a body, and adds that condemnation can be escaped by grace. The first consideration parallels Lombard’s argument about the continued institution. -/
theorem the_continued_order_of_embodiment_and_the_possibility_of_rescue_answer_separate_premises_of_the_precious_vessel_objection
    {F : Type}
    (union fault : F)
    (instituted continued disordered foreseen mustCease : F → Prop)
    (rescue canEscape inevitable : Prop)
    (constitution : instituted union)
    (preserves : ∀ x, instituted x → continued x)
    (originalGood : ∀ x, instituted x → ¬ disordered x)
    (acquired : disordered fault)
    (knowledge : foreseen fault)
    (fitting : ∀ x, instituted x → continued x → ¬ mustCease x)
    (grace : rescue)
    (possibility : rescue → canEscape)
    (necessity : inevitable → ¬ canEscape) :
    (continued union ∧ ¬ mustCease union) ∧ (canEscape ∧ ¬ inevitable) := by
  have r := Lombard.a_foreseen_fault_in_the_continued_human_order_gives_no_unqualified_obligation_to_abandon_that_order union fault instituted continued disordered foreseen mustCease constitution preserves originalGood acquired knowledge fitting
  have e := possibility grace
  exact ⟨⟨r.1.1,r.1.2.2⟩,e,fun h => necessity h e⟩

/-- I-II.83.1, s. c.. Aquinas reads Romans 7:18 through the opposition of fault and virtue. The inference concerns capacity for moral good as a subject. -/
theorem the_common_subject_required_by_virtue_and_its_opposite_limits_the_application_of_pauls_statement_about_the_good_absent_from_the_flesh
    {B : Type}
    (flesh : B)
    (capableVirtue subjectFault bodilyGood : B → Prop)
    (paul : ¬ capableVirtue flesh)
    (contraries : ∀ b, subjectFault b → capableVirtue b)
    (creature : bodilyGood flesh) :
    (bodilyGood flesh ∧ ¬ subjectFault flesh) ∧ ¬ (∀ b, bodilyGood b → capableVirtue b) := ⟨⟨creature,fun f => paul (contraries _ f)⟩,fun all => paul (all _ creature)⟩

/-- I-II.83.1, co.. Aquinas compares willing an act, using organs instrumentally in that act, and the later operation of nutrition. A natural consequence need not be a further fault of the subject. -/
theorem in_the_example_of_eating_moving_the_hand_and_mouth_can_be_voluntary_while_the_ensuing_digestive_operation_lacks_that_relation_to_the_will
    {E : Type}
    (taking digesting : E)
    (bodily governed instrument culpable : E → Prop)
    (cases : bodily taking ∧ bodily digesting)
    (direction : governed taking ∧ ¬ governed digesting)
    (useRule : ∀ e, bodily e → governed e → instrument e)
    (moral : ∀ e, culpable e → governed e) :
    (instrument taking ∧ ¬ culpable digesting) ∧ ¬ (∀ e, bodily e → governed e) := ⟨⟨useRule _ cases.1 direction.1,fun c => direction.2 (moral _ c)⟩,fun all => direction.2 (all _ cases.2)⟩

end Aquinas.TheLawInTheMembersAndTheOrderOfEmbodiment
