import Scholasticism.Lombard.CreatedVestigeArguments
import Scholasticism.Lombard.TrinitarianWitnessArguments
import Scholasticism.Aquinas.PersonalExclusionsInScriptureAndPrayer

namespace Aquinas.Prima

/-- ST I. 32.1, arg. 1 What would the philosophers have to mean. -/
theorem a_philosophical_three_a_word_and_a_return_of_love_count_as_personal_knowledge_only_under_an_identification_of_senses
    (Person Kind : Type)
    (philosopher : Person)
    (word personalOrigin : Kind)
    (grasps : Person → Kind → Prop)
    (corresponds : Kind → Kind → Prop)
    (reported : grasps philosopher word ∧ corresponds word personalOrigin)
    (strongReading : ∀ p k j, grasps p k → corresponds k j → grasps p j)
    : grasps philosopher personalOrigin ∧ (∃ k, grasps philosopher k ∧ corresponds k personalOrigin) := ⟨strongReading _ _ _ reported.1 reported.2,⟨word,reported⟩⟩

/-- ST I. 32.1, arg. 1 How the Egyptian example enters the objection. -/
theorem failing_at_a_third_sign_does_not_entail_demonstrating_two_persons_without_two_further_identifications
    (Person Kind : Type)
    (first second third : Kind)
    (father son : Person)
    (performs : Kind → Prop)
    (indicates : Kind → Person → Prop)
    (knows : Person → Prop)
    (signs : performs first ∧ performs second ∧ ¬ performs third)
    (reading : indicates first father ∧ indicates second son)
    (bridge : ∀ k p, performs k → indicates k p → knows p)
    (distinct : father ≠ son)
    : (∃ p q, knows p ∧ knows q ∧ p ≠ q) ∧ ¬ performs third := ⟨⟨father,son,bridge _ _ signs.1 reading.1,bridge _ _ signs.2.1 reading.2,distinct⟩,signs.2.2⟩

/-- ST I. 32.1, arg. 2 Richard’s qualification. -/
theorem the_existence_of_a_necessary_reason_and_its_discovery_by_a_human_inquirer_are_separate_claims
    (Kind : Type)
    (reason : Kind)
    (necessary accessible : Kind → Prop)
    (existsReason : necessary reason)
    (limitOfInquiry : ∀ k, necessary k → ¬ accessible k)
    : (∃ k, necessary k) ∧ ¬ (∃ k, necessary k ∧ accessible k) := ⟨⟨reason,existsReason⟩,by rintro ⟨k,n,h⟩; exact limitOfInquiry _ n h⟩

/-- ST I. 32.1, arg. 3 Can teaching exceed natural discovery. -/
theorem the_nonsuperfluity_of_revelation_entails_natural_access_only_under_a_rule_identifying_its_purpose_with_demonstration
    (Kind : Type)
    (mystery : Kind)
    (taught useful discoverable : Kind → Prop)
    (revelation : taught mystery ∧ useful mystery)
    (redundant : ∀ k, taught k → ¬ discoverable k → ¬ useful k)
    : discoverable mystery ∧ (∃ k, taught k ∧ useful k) := by
  classical
  by_cases d : discoverable mystery
  · exact ⟨d,⟨mystery,revelation⟩⟩
  · exact (redundant _ revelation.1 d revelation.2).elim

/-- ST I. 32.1, s. c. What Hilary and Ambrose deny. -/
theorem an_unresolved_mode_of_generation_blocks_a_method_required_to_reach_each_distinguishing_origin
    (Person Kind : Type)
    (investigator : Person)
    (generation : Kind)
    (explains : Person → Kind → Prop)
    (establishesTrinity : Person → Prop)
    (boundary : ¬ explains investigator generation)
    (requisite : ∀ p, establishesTrinity p → explains p generation)
    : ¬ establishesTrinity investigator ∧ ¬ (∀ p k, ¬ explains p k → establishesTrinity p) := by
  have h : ¬ establishesTrinity investigator := fun d => boundary (requisite _ d)
  exact ⟨h,fun r => h (r _ _ boundary)⟩

/-- ST I. 32.1, co. The limit of the natural route. -/
theorem the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common
    (Kind : Type)
    (production origin : Kind)
    (natural byEffects shared personal : Kind → Prop)
    (route : ∀ k, natural k → byEffects k)
    (cause : ∀ k, byEffects k → shared k)
    (property : ∀ k, personal k → ¬ shared k)
    (sample : natural production ∧ personal origin)
    : (shared production ∧ ¬ natural origin) ∧ (∀ k, personal k → ¬ natural k) := by
  have h := natural_knowledge_reaches_common_causality Kind byEffects personal shared cause property
  have n (k : Kind) (p : personal k) : ¬ natural k := fun d => h k p (route k d)
  exact ⟨⟨cause _ (route _ sample.1),n _ sample.2⟩,n⟩

/-- ST I. 32.1, co. The earlier distinction in Lombard. -/
theorem a_created_vestige_can_be_recognized_without_either_revelatory_route_to_sufficient_personal_knowledge
    (Kind : Type)
    (observer : Kind)
    (vestige taught inspired sufficient : Kind → Prop)
    (works : vestige observer)
    (untaught : ¬ taught observer)
    (unaided : ¬ inspired observer)
    (routes : ∀ p, sufficient p → taught p ∨ inspired p)
    : (∃ p, vestige p ∧ ¬ sufficient p) ∧ ¬ (∀ p, vestige p → sufficient p) := by
  have h := Lombard.recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge observer vestige taught inspired sufficient works untaught unaided routes
  obtain ⟨p,v,n⟩ := h
  exact ⟨⟨p,v,n⟩,fun t => n (t _ v)⟩

/-- ST I. 32.1, co. Faith and the audience to whom an authority is offered. -/
theorem a_shared_scriptural_authority_can_warrant_faith_even_when_one_hearer_cannot_supply_a_natural_defense
    (Person Kind : Type)
    (mystery : Kind)
    (learner questioner : Person)
    (attested believed : Kind → Prop)
    (grasps : Person → Kind → Prop)
    (authority : attested mystery)
    (warrant : ∀ k, attested k → believed k)
    (limited : ¬ grasps questioner mystery)
    (instruction : grasps learner mystery)
    : believed mystery ∧ (∃ p, grasps p mystery) ∧ ¬ (∀ k, believed k → (∀ p, grasps p k)) := by
  have h := Lombard.scriptural_warrant_for_a_doctrine_does_not_depend_on_every_hearer_finding_its_defense mystery questioner learner attested believed grasps authority warrant limited instruction
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- ST I. 32.1, co. The task before a hearer who rejects the authorities. -/
theorem the_failure_of_a_proposed_demonstration_does_not_establish_impossibility_when_a_coherent_case_remains
    (Kind : Type)
    (withClaim withoutClaim : Kind)
    (premises claim : Kind → Prop)
    (possible : premises withClaim ∧ claim withClaim)
    (alternative : premises withoutClaim ∧ ¬ claim withoutClaim)
    : ¬ (∀ k, premises k → claim k) ∧ ¬ (∀ k, premises k → ¬ claim k) := ⟨fun h => alternative.2 (h _ alternative.1),fun h => h _ possible.1 possible.2⟩

/-- ST I. 32.1, ad 1 Aristotle’s comparison. -/
theorem a_threefold_act_of_worship_does_not_count_three_subjects_of_worship
    (Kind : Type)
    (first middle last : Kind)
    (addressedTo : Kind → Kind)
    (objectOfWorship : Kind)
    (acts : first ≠ middle ∧ middle ≠ last ∧ first ≠ last)
    (address : addressedTo first = objectOfWorship ∧ addressedTo middle = objectOfWorship ∧ addressedTo last = objectOfWorship)
    : (first ≠ last ∧ addressedTo first = addressedTo last) ∧ ¬ (∀ x y, x ≠ y → addressedTo x ≠ addressedTo y) := by
  have e := address.1.trans address.2.2.symm
  exact ⟨⟨acts.2.2,e⟩,fun h => h _ _ acts.2.2 e⟩

/-- ST I. 32.1, ad 1 The printed Word and its two senses. -/
theorem apprehending_the_divine_exemplar_as_word_does_not_yet_apprehend_the_word_as_a_begotten_person
    (Person Kind : Type)
    (philosopher : Person)
    (exemplar personalWord : Kind)
    (understands : Person → Kind → Prop)
    (grasp : understands philosopher exemplar)
    (limitOfReading : ¬ understands philosopher personalWord)
    : exemplar ≠ personalWord ∧ ¬ (∀ p, understands p exemplar ↔ understands p personalWord) := by
  have d : exemplar ≠ personalWord := fun e => limitOfReading (e ▸ grasp)
  exact ⟨d,fun h => limitOfReading ((h _).mp grasp)⟩

/-- ST I. 32.1, ad 1 Two readings of the magicians. -/
theorem the_missing_third_sign_admits_a_moral_and_a_metaphysical_reading_with_distinct_premises
    (Person Kind : Type)
    (philosopher first mind father son : Person)
    (knowsGood givesGlory : Person → Prop)
    (substance : Person → Kind)
    (moral : knowsGood philosopher ∧ ¬ givesGlory philosopher)
    (ordered : substance first ≠ substance mind)
    (consubstantial : substance father = substance son)
    : (¬ (∀ p, knowsGood p → givesGlory p)) ∧ ¬ (substance first = substance father ∧ substance mind = substance son) := ⟨fun r => moral.2 (r _ moral.1),fun h => ordered (h.1.trans (consubstantial.trans h.2.symm))⟩

/-- ST I. 32.1, ad 1 The monads and the heat of love. -/
theorem one_source_producing_one_world_can_fit_the_monad_saying_without_a_personal_generation
    (Kind : Type)
    (worldOrigin : Kind)
    (fitsSaying outward immanent : Kind → Prop)
    (cosmic : fitsSaying worldOrigin ∧ outward worldOrigin)
    (distinction : ∀ k, outward k → ¬ immanent k)
    : (∃ k, fitsSaying k ∧ ¬ immanent k) ∧ ¬ (∀ k, fitsSaying k → immanent k) := by
  have n := distinction _ cosmic.2
  exact ⟨⟨worldOrigin,cosmic.1,n⟩,fun h => n (h _ cosmic.1)⟩

/-- ST I. 32.1, ad 2 Demonstration and agreement with appearances. -/
theorem two_different_hypotheses_can_save_the_same_appearances_without_demonstrating_either_from_the_data
    (Person Kind : Type)
    (first second : Person)
    (predicts : Person → Kind)
    (appearances : Kind)
    (fits : predicts first = appearances ∧ predicts second = appearances)
    (alternatives : first ≠ second)
    : (predicts first = predicts second ∧ first ≠ second) ∧ ¬ (∀ p q, predicts p = predicts q → p = q) := by
  have e := fits.1.trans fits.2.symm
  exact ⟨⟨e,alternatives⟩,fun h => alternatives (h _ _ e)⟩

/-- ST I. 32.1, ad 2 The limits of an argument from infinite goodness. -/
theorem creation_from_nothing_can_exhibit_unbounded_power_without_a_recipient_of_unbounded_perfection
    (Kind : Type)
    (god world : Kind)
    (infinite fromNothing : Kind → Prop)
    (communicates : Kind → Kind → Prop)
    (source : infinite god)
    (work : fromNothing world ∧ communicates god world)
    (finiteReception : ¬ infinite world)
    : (∃ p q, infinite p ∧ communicates p q ∧ fromNothing q) ∧ ¬ (∀ p q, infinite p → communicates p q → infinite q) := ⟨⟨god,world,source,work.2,work.1⟩,fun r => finiteReception (r _ _ source work.2)⟩

/-- ST I. 32.1, ad 2 The scope of the saying about fellowship. -/
theorem the_need_for_anothers_good_to_complete_joy_depends_on_a_deficiency_in_ones_own_good
    (Kind : Type)
    (human god : Kind)
    (joyful complete needsAnother : Kind → Prop)
    (createdCase : joyful human ∧ needsAnother human)
    (divineCase : joyful god ∧ complete god)
    (need : ∀ p, needsAnother p → ¬ complete p)
    : (∃ p, joyful p ∧ needsAnother p) ∧ ¬ needsAnother god ∧ ¬ (∀ p, joyful p → needsAnother p) := by
  have n : ¬ needsAnother god := fun h => need _ h divineCase.2
  exact ⟨⟨human,createdCase⟩,n,fun r => n (r _ divineCase.1)⟩

/-- ST I. 32.1, ad 2 A likeness of intellect and will. -/
theorem one_human_mind_with_an_inward_word_and_love_does_not_supply_an_identity_assignment_to_distinct_divine_persons
    (Kind Person : Type)
    (self : Kind)
    (father son : Person)
    (assignment : Kind → Person)
    (word love : Kind → Prop)
    (human : word self ∧ love self)
    (persons : father ≠ son)
    : (∃ p, word p ∧ love p) ∧ ¬ (assignment self = father ∧ assignment self = son) := ⟨⟨self,human⟩,Lombard.one_human_bearer_cannot_represent_each_divine_person_by_identity self father son assignment persons⟩

/-- ST I. 32.1, ad 3 Genesis, the Word, and love. -/
theorem the_revelation_of_word_and_love_rules_out_two_different_explanations_of_creation
    (Kind : Type)
    (making : Kind)
    (byWord forLove naturalNecessity externalNeed : Kind → Prop)
    (genesis : byWord making ∧ forLove making)
    (wordRule : ∀ k, byWord k → ¬ naturalNecessity k)
    (loveRule : ∀ k, forLove k → ¬ externalNeed k)
    : (¬ naturalNecessity making ∧ ¬ externalNeed making) ∧ ¬ (∀ k, byWord k → externalNeed k) := ⟨⟨wordRule _ genesis.1,loveRule _ genesis.2⟩,fun h => loveRule _ genesis.2 (h _ genesis.1)⟩

/-- ST I. 32.1, ad 3 The principal purpose Aquinas names. -/
theorem a_revelation_needed_to_understand_salvation_can_have_a_purpose_beyond_natural_discovery
    (Kind : Type)
    (trinitarianTeaching : Kind)
    (makesKnownMission makesKnownGift aidsSalvation demonstrable : Kind → Prop)
    (content : makesKnownMission trinitarianTeaching ∧ makesKnownGift trinitarianTeaching)
    (purpose : ∀ k, makesKnownMission k → makesKnownGift k → aidsSalvation k)
    (limitToReason : ¬ demonstrable trinitarianTeaching)
    : aidsSalvation trinitarianTeaching ∧ ¬ (∀ k, aidsSalvation k → demonstrable k) := by
  have h := purpose _ content.1 content.2
  exact ⟨h,fun r => limitToReason (r _ h)⟩

end Aquinas.Prima
