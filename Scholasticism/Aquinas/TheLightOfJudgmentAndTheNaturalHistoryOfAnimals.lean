import Scholasticism.Aquinas.ParticipationSenseAndTheAgentThatMakesAPotentialObjectIntelligible

namespace Aquinas.Prima

/-- ST I. 84.5, arg. 1 The mirror as an object of sight. -/
theorem the_priority_of_a_known_mirror_yields_an_objection_to_seeing_an_exemplar_as_object_in_this_life
    (Knower Object : Type)
    (pilgrim : Knower)
    (mirror stone : Object)
    (readsIn : Knower → Object → Object → Prop)
    (sees : Knower → Object → Prop)
    (priority : ∀ p obj m, readsIn p obj m → sees p m)
    (hiddenMirror : ¬ sees pilgrim mirror)
    : ¬ readsIn pilgrim stone mirror ∧ ¬ (∀ obj, readsIn pilgrim obj mirror) := by
  have n := fun h => hiddenMirror (priority pilgrim stone mirror h)
  exact ⟨n,fun all => n (all stone)⟩

/-- ST I. 84.5, arg. 2 Romans on what is seen from effects. -/
theorem ascending_from_a_created_effect_in_knowledge_can_reverse_the_order_of_its_dependence_in_being
    (Thing : Type)
    (effect cause : Thing)
    (firstInInquiry firstInBeing : Thing → Thing → Prop)
    (ascent : firstInInquiry effect cause)
    (creation : firstInBeing cause effect)
    (strict : ∀ x y, firstInInquiry x y → ¬ firstInInquiry y x)
    : (firstInInquiry effect cause ∧ firstInBeing cause effect) ∧ ¬ (∀ x y, firstInBeing x y → firstInInquiry x y) := by
  exact ⟨⟨ascent,creation⟩,fun all => strict _ _ ascent (all _ _ creation)⟩

/-- ST I. 84.5, arg. 3 What Augustine means by an idea. -/
theorem placing_each_exemplar_in_the_divine_mind_excludes_the_inference_to_a_second_set_of_self_subsisting_exemplars
    (Form : Type)
    (pattern : Form)
    (idea inDivineMind independent : Form → Prop)
    (name : idea pattern)
    (place : inDivineMind pattern)
    (inclusion : ∀ f, inDivineMind f → ¬ independent f)
    : (idea pattern ∧ ¬ independent pattern) ∧ ¬ (∀ f, idea f → independent f) := by
  have n := inclusion _ place
  exact ⟨⟨name,n⟩,fun all => n (all _ name)⟩

/-- ST I. 84.5, s. c. Two readers of Genesis. -/
theorem two_readers_can_recognize_both_interpretations_as_true_without_seeing_which_moses_intended
    (Reader Reading : Type)
    (one two : Reader)
    (first second : Reading)
    (seesTruth seesIntention : Reader → Reading → Prop)
    (firstReader : seesTruth one first ∧ seesTruth one second)
    (otherReader : seesTruth two first ∧ seesTruth two second)
    (interior : ¬ seesIntention one first ∧ ¬ seesIntention two second)
    : (seesTruth one second ∧ seesTruth two first) ∧ ¬ (∀ p r, seesTruth p r → seesIntention p r) ∧ ¬ (∀ r, seesTruth one r → seesTruth two r → seesIntention two r) := by
  exact ⟨⟨firstReader.2,otherReader.1⟩,fun all => interior.1 (all _ _ firstReader.1),fun all => interior.2 (all _ firstReader.2 otherReader.2)⟩

/-- ST I. 84.5, co. The Egyptian gold in Christian Doctrine. -/
theorem appropriating_a_true_teaching_and_leaving_a_superstition_can_be_required_by_one_rule_for_reading_another_tradition
    (Teaching : Type)
    (precept superstition : Teaching)
    (inherited sound apt receive : Teaching → Prop)
    (source : inherited precept ∧ inherited superstition)
    (positive : sound precept ∧ apt precept)
    (negative : ¬ sound superstition)
    (rule : ∀ t, receive t ↔ sound t ∧ apt t)
    : (receive precept ∧ ¬ receive superstition) ∧ ¬ (∀ t, inherited t → receive t) ∧ ¬ (∀ t, inherited t → ¬ receive t) := by
  have p := (rule _).2 positive
  have n := fun h => negative ((rule _).1 h).1
  exact ⟨⟨p,n⟩,fun all => n (all _ source.2),fun all => all _ source.1 p⟩

/-- ST I. 84.5, co. Seeing in a mirror and seeing by the sun. -/
theorem the_sun_by_which_one_sees_can_enable_a_judgment_about_a_stone_without_being_the_object_of_that_judgment
    (Knower Content : Type)
    (mind source : Knower)
    (stone : Content)
    (participates sees : Knower → Knower → Prop)
    (perceives learnsUnder : Knower → Content → Prop)
    (light : participates mind source)
    (experience : perceives mind stone)
    (participation : ∀ x l f, participates x l → perceives x f → learnsUnder x f)
    (ordinary : ¬ sees mind source)
    : (learnsUnder mind stone ∧ ¬ sees mind source) ∧ ¬ (∀ x f, learnsUnder x f → sees x source) := by
  have h := a_participated_light_can_ground_knowledge_without_vision_of_its_source Knower Content mind source stone participates sees perceives learnsUnder light experience participation ordinary
  exact ⟨h,fun all => h.2 (all _ _ h.1)⟩

/-- ST I. 84.5, co. The seal and the empirical content. -/
theorem the_psalms_impress_of_light_can_be_common_to_two_inquirers_before_one_of_them_has_learned_a_particular_fact
    (Mind : Type)
    (observer novice : Mind)
    (light observedSpecies knowsKind : Mind → Prop)
    (illumination : light observer ∧ light novice)
    (evidence : observedSpecies observer ∧ ¬ observedSpecies novice)
    (rule : ∀ x, knowsKind x ↔ light x ∧ observedSpecies x)
    : (knowsKind observer ∧ ¬ knowsKind novice) ∧ ¬ (∀ x, light x → knowsKind x) := by
  have p := (rule _).2 ⟨illumination.1,evidence.1⟩
  have n := fun h => evidence.2 ((rule _).1 h).2
  exact ⟨⟨p,n⟩,fun all => n (all _ illumination.2)⟩

/-- ST I. 84.5, co. Augustine’s natural-history test. -/
theorem believing_all_temporal_things_to_have_eternal_reasons_does_not_determine_the_number_of_animal_kinds
    (Inventory : Type)
    (first second : Inventory)
    (conforms : Inventory → Prop)
    (kinds : Inventory → Nat)
    (ordered : conforms first ∧ conforms second)
    (counts : kinds first ≠ kinds second)
    : ¬ (∃ n, ∀ i, conforms i → kinds i = n) ∧ first ≠ second := by
  constructor
  · rintro ⟨n,h⟩
    exact counts ((h _ ordered.1).trans (h _ ordered.2).symm)
  · exact fun e => counts (congrArg kinds e)

/-- ST I. 84.5, co. The scope of the requirement of purity. -/
theorem the_capacity_for_direct_sight_of_an_eternal_reason_places_a_purity_condition_on_that_mode_of_knowledge
    (Mind Object Mode : Type)
    (learner : Mind)
    (creation exemplar : Object)
    (assent vision : Mode)
    (knows : Mind → Object → Mode → Prop)
    (pure : Mind → Prop)
    (profession : knows learner creation assent)
    (uncleansed : ¬ pure learner)
    (rule : ∀ m, knows m exemplar vision → pure m)
    : ¬ knows learner exemplar vision ∧ ¬ (creation = exemplar ∧ assent = vision) ∧ ¬ (∀ m t s, knows m t s → pure m) := by
  have h := Lombard.the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode learner creation exemplar assent vision knows pure profession uncleansed rule
  exact ⟨fun v => uncleansed (h.1 _ v),h.2.2,h.2.1⟩

end Aquinas.Prima
