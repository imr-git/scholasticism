import Scholasticism.Aquinas.TheLoveThatMovesStudyAndTheManyActsOfOneInquiryDisputed

namespace Aquinas.TheEffectsTheMirrorAndTheMovementsOfContemplationDisputed

inductive RichardGrade where
 | sensible | orderedSensible | intellectualMeasure | intelligible | disclosed | mystery
 deriving DecidableEq
def openToDiscovery : RichardGrade → Bool
 | .disclosed | .mystery => false
 | _ => true
def graspableByReason : RichardGrade → Bool
 | .mystery => false
 | _ => true

/-- II-II.180.4, arg. 1. The psalmist praises the wonderful works of God. Aquinas places a work within contemplative life insofar as considering it leads the knower toward its cause. Under that specified ordering a genuine subordinate aim can coexist with one principal aim. -/
theorem the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause
    {O : Type}
    (effectOf leads : O → O → Prop)
    (principal secondary : O → Prop)
    (effect cause : O)
    (creation : effectOf effect cause)
    (ascent : ∀ x y, effectOf x y → leads x y)
    (aim : principal cause)
    (order : ∀ x y, leads x y → principal y → secondary x) :
    principal cause ∧ secondary effect := Aquinas.ContemplationAndItsActs.considering_a_created_effect_can_serve_the_contemplation_of_divine_truth effectOf leads principal secondary effect cause creation ascent aim order

/-- II-II.180.4, ad 1. The reply reads the psalm about meditating on the works together with the turning toward God in another psalm. The movement from effect to cause supplies the relation required for the secondary object to belong. -/
theorem david_can_seek_knowledge_of_a_divine_work_for_the_sake_of_turning_to_god
    {O : Type}
    (effectOf leads : O → O → Prop)
    (principal secondary : O → Prop)
    (effect cause : O)
    (creation : effectOf effect cause)
    (ascent : ∀ x y, effectOf x y → leads x y)
    (aim : principal cause)
    (order : ∀ x y, leads x y → principal y → secondary x) :
    principal cause ∧ secondary effect := the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause effectOf leads principal secondary effect cause creation ascent aim order

/-- II-II.180.4, arg. 2. Bernard names majesty, judgments, benefits, and promises. Aquinas relates judgments to justice and gifts and promises to goodness or mercy. More than one effect can point to the same perfection, so enumerating effects need not enumerate principal ends. -/
theorem bernards_judgments_and_benefits_can_lead_to_different_perfections_attributed_to_the_same_god
    {E A : Type}
    (pointsTo : E → A → Prop)
    (judgmentAct benefit promise : E)
    (justice goodness : A)
    (judging : pointsTo judgmentAct justice)
    (granted : pointsTo benefit goodness)
    (promised : pointsTo promise goodness)
    (times : benefit ≠ promise) :
    pointsTo judgmentAct justice ∧ (∃ x y, x ≠ y ∧ pointsTo x goodness ∧ pointsTo y goodness) := ⟨judging,⟨benefit,promise,times,granted,promised⟩⟩

/-- II-II.180.4, ad 2. The reply distinguishes benefits already given from benefits promised. Both point to divine goodness, while judgments direct attention toward justice. The two relations can be kept distinct without creating a separate final end for each effect. -/
theorem a_benefit_already_conferred_and_a_benefit_promised_can_both_bear_on_the_knowledge_of_goodness
    {E A : Type}
    (pointsTo : E → A → Prop)
    (judgmentAct benefit promise : E)
    (justice goodness : A)
    (judging : pointsTo judgmentAct justice)
    (granted : pointsTo benefit goodness)
    (promised : pointsTo promise goodness)
    (times : benefit ≠ promise) :
    pointsTo judgmentAct justice ∧ (∃ x y, x ≠ y ∧ pointsTo x goodness ∧ pointsTo y goodness) := bernards_judgments_and_benefits_can_lead_to_different_perfections_attributed_to_the_same_god pointsTo judgmentAct benefit promise justice goodness judging granted promised times

/-- II-II.180.4, arg. 3. Richard of St Victor’s six grades range from perceiving bodies to truths apparently beyond reason. Aquinas’s reply distinguishes the capacity to discover a truth from the capacity to grasp it once revealed. At the fifth level the latter is affirmed; at the sixth it is denied. The finite model checks his interpretation of the comparison. -/
theorem richards_two_highest_grades_both_exceed_discovery_from_the_senses_while_differing_in_rational_grasp
:
    (∀ g, openToDiscovery g = true → graspableByReason g = true) ∧
      openToDiscovery .disclosed = false ∧ openToDiscovery .mystery = false ∧
      graspableByReason .disclosed = true ∧ graspableByReason .mystery = false := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro g
  cases g <;> decide

/-- II-II.180.4, ad 3. In the reply the fifth grade of intelligibles cannot be discovered from sensibles, yet reason can receive its content. The sixth is beyond both discovery and comprehension. This is a distinction between relations of human reason to a revealed truth; the item being discussed is not thereby classified as contradictory. -/
theorem the_fifth_and_sixth_grades_supply_a_counterexample_to_identifying_discovery_and_grasp
:
    ∃ g, openToDiscovery g = false ∧ graspableByReason g = true :=
  ⟨.disclosed,richards_two_highest_grades_both_exceed_discovery_from_the_senses_while_differing_in_rational_grasp.2.1,richards_two_highest_grades_both_exceed_discovery_from_the_senses_while_differing_in_rational_grasp.2.2.2.1⟩

/-- II-II.180.4, arg. 4. The objection treats every instance of intellectual perfection as a sufficient instance of the final perfection. Aquinas distinguishes learning a subordinate truth from reaching the end to which such knowledge is ordered. One such subordinate case breaks the universal implication. -/
theorem a_truth_that_perfects_a_knowers_intellect_need_not_be_the_ultimate_perfection_of_that_intellect
    {C : Type}
    (contributes ultimate : C → Prop)
    (effect divineTruth : C)
    (contribution : contributes effect ∧ ¬ ultimate effect)
    (finalAim : contributes divineTruth ∧ ultimate divineTruth) :
    effect ≠ divineTruth ∧ ¬ (∀ c, contributes c → ultimate c) := ⟨fun eq => contribution.2 (eq ▸ finalAim.2),fun h => contribution.2 (h _ contribution.1)⟩

/-- II-II.180.4, ad 4. The reply identifies divine truth as the last perfection of the intellect, and accepts other truths as perfective in relation to it. The proof keeps a contributory good distinct from the ultimate one. -/
theorem the_perfective_character_of_each_truth_does_not_make_every_truth_the_final_end
    {C : Type}
    (contributes ultimate : C → Prop)
    (effect divineTruth : C)
    (contribution : contributes effect ∧ ¬ ultimate effect)
    (finalAim : contributes divineTruth ∧ ultimate divineTruth) :
    effect ≠ divineTruth ∧ ¬ (∀ c, contributes c → ultimate c) := a_truth_that_perfects_a_knowers_intellect_need_not_be_the_ultimate_perfection_of_that_intellect contributes ultimate effect divineTruth contribution finalAim

/-- II-II.180.4, s. c.. Gregory says that contemplation seeks the principle, God. Aquinas expressly takes that as its principal object. A work known as leading toward that principle can be included under a secondary description agreeable to Gregory’s formulation. -/
theorem gregorys_principle_as_the_end_of_contemplation_allows_an_earlier_knowledge_of_its_effects
    {O : Type}
    (effectOf leads : O → O → Prop)
    (principal secondary : O → Prop)
    (work firstCause : O)
    (effect : effectOf work firstCause)
    (ascent : ∀ x y, effectOf x y → leads x y)
    (aim : principal firstCause)
    (ordering : ∀ x y, leads x y → principal y → secondary x) :
    principal firstCause ∧ secondary work := the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause effectOf leads principal secondary work firstCause effect ascent aim ordering

/-- II-II.180.5, arg. 1. Genesis 32 supplies the words face to face. Aquinas allows an imaginative appearance in which God spoke, or the use of face for recognition of the one known. The words are compatible with either mode of testimony and therefore cannot by themselves force the inference to essential sight. -/
theorem jacobs_words_face_to_face_can_signify_a_represented_form_or_an_experiential_recognition
    (figure recognition report : Prop)
    (alternatives : figure ∨ recognition)
    (first : figure → report)
    (second : recognition → report) :
    report := alternatives.elim first second

/-- II-II.180.5, ad 1. The reply invokes Dionysius and Gregory to distinguish the divine light itself from something apprehended beneath it. It offers two readings of Jacob’s words. The proof derives a common report from the alternatives while leaving their difference open. -/
theorem either_of_aquinass_two_readings_of_jacobs_face_saying_accounts_for_the_report
    (figure recognition report : Prop)
    (alternatives : figure ∨ recognition)
    (first : figure → report)
    (second : recognition → report) :
    report := jacobs_words_face_to_face_can_signify_a_represented_form_or_an_experiential_recognition figure recognition report alternatives first second

/-- II-II.180.5, arg. 2. Gregory describes the contemplative leaving behind the shadows of bodies. Aquinas differentiates the image employed in ordinary human knowing from the intelligible content reached. A person can employ an image without stopping at the image as the ultimate object. -/
theorem using_an_image_in_order_to_know_an_intelligible_truth_does_not_make_the_image_the_last_object_known
    {E : Type}
    (usesImage stopsAtImage understands : E → Prop)
    (reading : E)
    (symbol : usesImage reading)
    (meaning : understands reading ∧ ¬ stopsAtImage reading) :
    understands reading ∧ ¬ (∀ e, usesImage e → stopsAtImage e) := ⟨meaning.1,fun general => meaning.2 (general _ symbol)⟩

/-- II-II.180.5, ad 2. The reply affirms attention to phantasms while distinguishing the attained intelligible truth from stopping at the phantasm. Dionysius’s figured symbols of angelic orders furnish a theological example of that distinction. -/
theorem dionysiuss_symbols_can_bring_the_knower_beyond_the_figurative_medium_without_erasing_its_use
    {E : Type}
    (usesImage stopsAtImage understands : E → Prop)
    (reading : E)
    (symbol : usesImage reading)
    (meaning : understands reading ∧ ¬ stopsAtImage reading) :
    understands reading ∧ ¬ (∀ e, usesImage e → stopsAtImage e) := using_an_image_in_order_to_know_an_intelligible_truth_does_not_make_the_image_the_last_object_known usesImage stopsAtImage understands reading symbol meaning

/-- II-II.180.5, arg. 3. Gregory recounts Benedict seeing a globe of light and angels from a tower. Aquinas distinguishes the illumination under which he knew from seeing God’s own essence. This is the same distinction used in the Prima Pars for a judgment made through another’s light. -/
theorem seeing_other_things_in_a_light_does_not_entail_seeing_the_source_of_that_light
    {P : Type}
    (observer : P)
    (judgesInLight seesSource : P → Prop)
    (illumination : judgesInLight observer)
    (mediated : ¬ seesSource observer) :
    ¬ (∀ p, judgesInLight p → seesSource p) := Aquinas.Prima.illumination_by_a_source_does_not_require_seeing_the_source_itself P observer judgesInLight seesSource illumination mediated

/-- II-II.180.5, ad 3. The reply distinguishes seeing God in a received light from the clarity in which God is seen in himself. Gregory’s broad statement about all creation seeming narrow is an explanatory comparison and gives no firsthand identification of what Benedict saw. -/
theorem gregorys_light_in_benedicts_vision_can_be_the_condition_of_sight_without_being_the_object_seen_in_itself
    {P : Type}
    (observer : P)
    (judgesInLight seesSource : P → Prop)
    (illumination : judgesInLight observer)
    (mediated : ¬ seesSource observer) :
    ¬ (∀ p, judgesInLight p → seesSource p) := seeing_other_things_in_a_light_does_not_entail_seeing_the_source_of_that_light observer judgesInLight seesSource illumination mediated

/-- II-II.180.5, s. c.. Gregory excludes the full gaze upon the unbounded light during mortal life. Aquinas explicitly refers to the analysis of rapture, which distinguishes remaining alive from exercising ordinary sensory acts at that moment. Excluding image-mediated attention under the rule of essential vision derives the required limitation. -/
theorem gregorys_restriction_on_mortal_contemplation_can_be_stated_with_respect_to_ordinary_sensory_activity
    {E : Type}
    (sees uses attends : E → Prop)
    (episode : E)
    (vision : sees episode)
    (absorption : ∀ e, sees e → ¬ uses e)
    (mediation : ∀ e, attends e → uses e) :
    ¬ attends episode := Aquinas.RaptureAndKnowledge.vision_without_images_excludes_simultaneous_attention_to_sensed_objects sees uses attends episode vision absorption mediation

/-- II-II.180.6, arg. 1. The objection takes intellectual movement to contradict the repose praised in Wisdom 8. Aquinas borrows the image of movement for a completed operation of understanding. Outward rest and intellectual activity can coincide. -/
theorem a_motion_used_to_describe_the_understanding_does_not_end_the_external_rest_of_contemplation
    {E : Type}
    (thinking outward vital : E → Prop)
    (meditation : E)
    (wisdom : thinking meditation ∧ ¬ outward meditation)
    (operation : ∀ e, thinking e → vital e) :
    ∃ e, vital e ∧ ¬ outward e := Aquinas.TheLivingSubjectItsActivitiesAndTheEndOfAMixedLifeDisputed.rest_from_external_movement_can_coexist_with_an_act_of_intellect thinking outward vital meditation wisdom operation

/-- II-II.180.6, ad 1. The reply distinguishes corporeal movement outside from the interior movement of an intellectual operation, and puts the latter within the quiet of contemplation. This is the earlier distinction concerning motion present in an accomplished act. -/
theorem quiet_from_outward_occupation_can_include_the_motion_of_understanding
    {E : Type}
    (thinking outward vital : E → Prop)
    (meditation : E)
    (wisdom : thinking meditation ∧ ¬ outward meditation)
    (operation : ∀ e, thinking e → vital e) :
    ∃ e, vital e ∧ ¬ outward e := a_motion_used_to_describe_the_understanding_does_not_end_the_external_rest_of_contemplation thinking outward vital meditation wisdom operation

/-- II-II.180.6, arg. 2. Dionysius distinguishes the three movements separately for angels and souls. Aquinas ascribes immediate uniformity to angelic intellect and an ascent from sensible diversity and discursive reasoning to human intellect. The common term need not impose an identical path. -/
theorem a_shared_end_of_steady_contemplation_does_not_make_the_human_and_angelic_routes_identical
    {A : Type}
    (steady needsDiscourse : A → Prop)
    (angel human : A)
    (angelic : steady angel ∧ ¬ needsDiscourse angel)
    (humanRoute : steady human ∧ needsDiscourse human) :
    angel ≠ human ∧ ¬ (∀ a, steady a → needsDiscourse a) := ⟨fun eq => angelic.2 (eq ▸ humanRoute.2),fun h => angelic.2 (h _ angelic.1)⟩

/-- II-II.180.6, ad 2. The reply calls the angel’s straight motion providential and the human straight motion an ascent from sensible things. The model isolates the same point in the circular case. An intellect reaching steady attention by intermediate acts and one already steady can have the same end. -/
theorem similarity_to_angelic_uniformity_at_the_end_of_a_human_process_leaves_a_difference_in_how_it_is_attained
    {A : Type}
    (steady needsDiscourse : A → Prop)
    (angel human : A)
    (angelic : steady angel ∧ ¬ needsDiscourse angel)
    (humanRoute : steady human ∧ needsDiscourse human) :
    angel ≠ human ∧ ¬ (∀ a, steady a → needsDiscourse a) := a_shared_end_of_steady_contemplation_does_not_make_the_human_and_angelic_routes_identical steady needsDiscourse angel human angelic humanRoute

/-- II-II.180.6, arg. 3. Richard of St Victor compares operations to many movements of birds. Aquinas groups many trajectories of reasoning according to whether they move between objects and whether they retain a uniform reference. The two features can occur together in the oblique mode. -/
theorem a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination
    {A O : Type}
    (attends : A → O → Prop)
    (unified : A → Prop)
    (movement : A)
    (first second : O)
    (diversity : first ≠ second)
    (begins : attends movement first)
    (proceeds : attends movement second)
    (continuity : unified movement) :
    ∃ a, unified a ∧ (∃ x y, x ≠ y ∧ attends a x ∧ attends a y) := Aquinas.ContemplationAndItsActs.movement_in_thought_can_combine_variety_with_a_unifying_reference attends unified movement first second diversity begins proceeds continuity

/-- II-II.180.6, ad 3. The reply connects movement up and down with whole and part or genus and species, side to side with opposites, and forward and backward with cause and effect. Several such differences can enter one discourse guided by illumination. The proof exhibits the relevant pair of properties without reducing each analogy to geometry. -/
theorem richards_many_images_of_reasoning_can_include_variety_of_objects_under_a_single_reference
    {A O : Type}
    (attends : A → O → Prop)
    (unified : A → Prop)
    (movement : A)
    (first second : O)
    (diversity : first ≠ second)
    (begins : attends movement first)
    (proceeds : attends movement second)
    (continuity : unified movement) :
    ∃ a, unified a ∧ (∃ x y, x ≠ y ∧ attends a x ∧ attends a y) := a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination attends unified movement first second diversity begins proceeds continuity

/-- II-II.180.6, s. c.. The counter cites Dionysius’s authority. In his exposition Aquinas reads the oblique as combining features of the straight and circular motions. The model constructs a case in which one movement attends to two distinct objects while preserving a common reference. -/
theorem dionysiuss_oblique_motion_is_consistent_with_both_change_of_subject_and_stability_of_reference
    {A O : Type}
    (attends : A → O → Prop)
    (unified : A → Prop)
    (movement : A)
    (first second : O)
    (diversity : first ≠ second)
    (begins : attends movement first)
    (proceeds : attends movement second)
    (continuity : unified movement) :
    ∃ a, unified a ∧ (∃ x y, x ≠ y ∧ attends a x ∧ attends a y) := a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination attends unified movement first second diversity begins proceeds continuity

end Aquinas.TheEffectsTheMirrorAndTheMovementsOfContemplationDisputed
