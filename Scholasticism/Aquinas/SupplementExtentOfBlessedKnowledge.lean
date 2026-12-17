import Scholasticism.Aquinas.SupplementSeeingGodInCreatedThings

import Scholasticism.Aquinas.KnowledgeInChrist
import Scholasticism.Lombard.FullnessAndScopeOfWisdomArguments

namespace Aquinas.Supplement

/-- ST Suppl. 92.3, arg. 1 Isidore and equality with angels. -/
theorem isidores_angelic_foreknowledge_transfers_to_the_blessed_only_over_the_same_domain_and_under_an_epistemic_reading_of_equality
    (Person Kind : Type)
    (angel saint : Person)
    (occurs : Kind → Prop)
    (knows : Person → Kind → Prop)
    (isidore : ∀ k, occurs k → knows angel k)
    (equality : ∀ k, knows angel k → knows saint k)
    : ∀ k, occurs k → knows saint k := fun k h => equality _ (isidore _ h)

/-- ST Suppl. 92.3, arg. 2 Gregory’s question. -/
theorem knowing_the_knower_of_everything_gives_knowledge_of_everything_only_under_a_transmission_rule
    (Person Kind : Type)
    (god saint : Person)
    (knowsPerson : Person → Person → Prop)
    (knows : Person → Kind → Prop)
    (vision : knowsPerson saint god)
    (divineKnowledge : ∀ k, knows god k)
    (transfer : ∀ k, knowsPerson saint god → knows god k → knows saint k)
    : ∀ k, knows saint k := fun k => transfer _ vision (divineKnowledge k)

/-- ST Suppl. 92.3, arg. 3 Aristotle on greater and lesser intelligibles. -/
theorem greater_capacity_after_knowing_the_highest_does_not_yield_actual_knowledge_without_a_further_step
    (Kind : Type)
    (lesser accessible known : Kind → Prop)
    (increase : ∀ k, lesser k → accessible k)
    (actualization : ∀ k, accessible k → known k)
    : ∀ k, lesser k → known k := fun k h => actualization _ (increase _ h)

/-- ST Suppl. 92.3, arg. 4 Gregory on a world made small. -/
theorem the_absence_of_excessive_difficulty_entails_universal_knowledge_only_if_there_are_no_other_impediments
    (Kind : Type)
    (created exceeds known : Kind → Prop)
    (gregory : ∀ k, created k → ¬ exceeds k)
    (onlyBarrier : ∀ k, ¬ known k → exceeds k)
    : ∀ k, created k → known k := fun k h => Classical.byContradiction (fun miss => gregory _ h (onlyBarrier _ miss))

/-- ST Suppl. 92.3, arg. 5 What it means to perfect passive potency. -/
theorem perfection_of_the_possible_intellect_implies_universal_actualization_only_under_an_exhaustive_criterion_of_perfection
    (Kind : Type)
    (capable known : Kind → Prop)
    (imperfect : Prop)
    (range : ∀ k, capable k)
    (completion : ¬ imperfect)
    (exhaustive : ∀ k, capable k → ¬ known k → imperfect)
    : ∀ k, known k := fun k => Classical.byContradiction (fun h => completion (exhaustive _ (range k) h))

/-- ST Suppl. 92.3, arg. 6 A mirror containing the forms of all. -/
theorem the_mirror_inference_requires_every_reflected_thing_to_be_visible_to_anyone_who_sees_the_mirror
    (Kind : Type)
    (creature represented seen : Kind → Prop)
    (seesMirror : Prop)
    (word : seesMirror)
    (reflection : ∀ k, creature k → represented k)
    (transfer : ∀ k, seesMirror → represented k → seen k)
    : ∀ k, creature k → seen k := fun k h => transfer _ word (reflection _ h)

/-- ST Suppl. 92.3, arg. 7 Proverbs and the desire to know. -/
theorem the_promise_to_satisfy_desire_entails_every_item_of_knowledge_only_on_a_distributive_reading_of_natural_desire
    (Kind : Type)
    (desired known : Kind → Prop)
    (distributed : ∀ k, desired k)
    (promise : ∀ k, desired k → known k)
    : ∀ k, known k := fun k => promise _ (distributed k)

/-- ST Suppl. 92.3, arg. 8 What does ignorance mean?. -/
theorem removal_of_every_penalty_eliminates_all_nescience_only_if_every_failure_to_know_is_penal
    (Kind : Type)
    (known penal : Kind → Prop)
    (classification : ∀ k, ¬ known k → penal k)
    (glory : ∀ k, ¬ penal k)
    : ∀ k, known k := fun k => Classical.byContradiction (fun h => glory k (classification _ h))

/-- ST Suppl. 92.3, arg. 9 Philippians and conformity to Christ. -/
theorem christlike_conformity_confers_an_equal_scope_of_knowledge_only_if_the_likeness_preserves_each_item
    (Person Kind : Type)
    (christ saint : Person)
    (knows : Person → Kind → Prop)
    (actual : Kind → Prop)
    (christKnowledge : ∀ k, actual k → knows christ k)
    (equalScope : ∀ k, knows christ k → knows saint k)
    : ∀ k, actual k → knows saint k := fun k h => equalScope _ (christKnowledge _ h)

/-- ST Suppl. 92.3, arg. 10 A form representing many things. -/
theorem representation_of_everything_in_the_divine_form_yields_knowledge_of_each_only_if_each_is_apprehended_in_that_respect
    (Kind : Type)
    (represented received known : Kind → Prop)
    (divineForm : ∀ k, represented k)
    (universalReception : ∀ k, represented k → received k)
    (exercise : ∀ k, received k → known k)
    : ∀ k, known k := fun k => exercise _ (universalReception _ (divineForm k))

/-- ST Suppl. 92.3, arg. 11 The Commentator’s comparison. -/
theorem a_comparison_with_the_agent_intellect_presupposes_the_same_proportion_to_the_possible_intellect
    (Kind : Type)
    (agentDomain divineDomain received known : Kind → Prop)
    (greater : ∀ k, agentDomain k → divineDomain k)
    (proportional : ∀ k, divineDomain k → received k)
    (effect : ∀ k, received k → known k)
    : (∀ k, divineDomain k → known k) ∧ (∀ k, agentDomain k → known k) := ⟨fun k h => effect _ (proportional _ h),fun k h => effect _ (proportional _ (greater _ h))⟩

/-- ST Suppl. 92.3, arg. 12 The end of angelic offices. -/
theorem the_end_of_new_instruction_implies_no_remaining_unknown_only_if_every_unknown_would_continue_to_generate_instruction
    (Kind : Type)
    (known taught : Kind → Prop)
    (officeEnds : ∀ k, ¬ taught k)
    (demand : ∀ k, ¬ known k → taught k)
    : ∀ k, known k := fun k => Classical.byContradiction (fun h => officeEnds k (demand _ h))

/-- ST Suppl. 92.3, s. c. 1 Dionysius on illumination of lower angels. -/
theorem an_angel_who_sees_god_and_can_still_be_taught_is_a_counterexample_to_the_universal_claim
    (Person Kind : Type)
    (angel : Person)
    (lesson : Kind)
    (sees : Person → Prop)
    (knows : Person → Kind → Prop)
    (vision : sees angel)
    (purgation : ¬ knows angel lesson)
    : ¬ (∀ p, sees p → (∀ k, knows p k)) := fun h => purgation (h _ vision lesson)

/-- ST Suppl. 92.3, s. c. 2 The gift not by measure in John 3. -/
theorem johns_measureless_gift_selects_christ_if_exhaustive_knowledge_in_the_word_requires_that_gift
    (Person : Type)
    (christ : Person)
    (unmeasured exhaustive : Person → Prop)
    (exclusive : ∀ p, unmeasured p → p = christ)
    (ground : ∀ p, exhaustive p → unmeasured p)
    : ∀ p, exhaustive p → p = christ := fun p h => exclusive _ (ground _ h)

/-- ST Suppl. 92.3, s. c. 3 Different degrees of seeing a principle. -/
theorem strictly_greater_knowledge_of_effects_suffices_to_refute_universal_scope_for_every_seer
    (Person Kind : Type)
    (high low : Person)
    (knows : Person → Kind → Prop)
    (sees : Person → Prop)
    (lower : sees low)
    (distinction : ∃ k, knows high k ∧ ¬ knows low k)
    : ¬ (∀ p, sees p → (∀ k, knows p k)) := fun h => distinction.elim (fun k w => w.2 (h _ lower k))

/-- ST Suppl. 92.3, co. Knowledge of actual things and of possible effects. -/
theorem the_earlier_limit_on_comprehension_excludes_knowledge_of_every_possible_divine_effect_for_each_creature
    (Person Kind : Type)
    (saint : Person)
    (created comprehends : Person → Prop)
    (possible : Kind → Prop)
    (knows : Person → Kind → Prop)
    (exhaustion : ∀ p, (∀ k, possible k → knows p k) → comprehends p)
    (limit : ∀ p, created p → ¬ comprehends p)
    (subject : created saint)
    : ∃ k, possible k ∧ ¬ knows saint k := Aquinas.Prima.all_possible_effects_would_comprehend_power _ _ _ _ _ _ exhaustion limit _ subject

/-- ST Suppl. 92.3, co. The exceptional scope of Christ’s human knowledge. -/
theorem the_judicial_scope_of_christs_human_knowledge_includes_actual_things_without_exhausting_divine_power
    (Person Kind : Type)
    (christ : Person)
    (created comprehends : Person → Prop)
    (actual createdPossible possible judges : Kind → Prop)
    (knows : Person → Kind → Prop)
    (soul : created christ)
    (jurisdiction : ∀ e, actual e → judges e)
    (office : ∀ e, judges e → knows christ e)
    (creature : ∀ e, createdPossible e → knows christ e)
    (exhaustive : ∀ p, (∀ e, possible e → knows p e) → comprehends p)
    (finite : ∀ p, created p → ¬ comprehends p)
    : (∀ e, actual e → knows christ e) ∧ (∃ e, possible e ∧ ¬ actual e ∧ ¬ knows christ e) := by
  obtain ⟨a,_,e,hp,ha,_,hk⟩ := Aquinas.KnowledgeInChrist.the_judges_scope_and_unactualized_divine_possibilities _ _ _ _ _ _ _ _ soul jurisdiction office creature exhaustive finite
  exact ⟨a,⟨e,hp,ha,hk⟩⟩

/-- ST Suppl. 92.3, co. The temporal scope of the two opinions. -/
theorem present_angelic_learning_is_consistent_with_a_final_state_where_everyone_knows_every_actual_thing

    : ∃ knows : Nat → Nat → Prop, (∃ e, ¬ knows 0 e) ∧ (∀ e, knows 1 e) := ⟨fun t _ => t=1,⟨0,by decide⟩,fun _ => rfl⟩

/-- ST Suppl. 92.3, ad 1 What angels know before things take place. -/
theorem equal_coverage_of_objects_does_not_require_equal_clarity_about_their_intelligible_aspects
    (Person Kind : Type)
    (higher lower : Person)
    (item : Kind)
    (knows : Person → Kind → Prop)
    (clarity : Person → Kind → Nat)
    (scope : ∀ k, knows lower k ↔ knows higher k)
    (difference : clarity lower item < clarity higher item)
    : (∀ k, knows lower k ↔ knows higher k) ∧ ¬ (∀ k, clarity lower k = clarity higher k) := Lombard.coextensive_knowledge_does_not_require_equal_clarity_of_knowing _ _ _ _ _ scope difference

/-- ST Suppl. 92.3, ad 2 Gregory’s statement and the finite receiver. -/
theorem universal_sufficiency_of_the_medium_can_coexist_with_a_receiver_missing_one_object
    (Kind : Type)
    (item : Kind)
    (represented received known : Kind → Prop)
    (fullness : ∀ k, represented k)
    (limit : ¬ received item)
    (necessity : ∀ k, known k → received k)
    : ∃ k, represented k ∧ ¬ known k := ⟨item,fullness _,fun h => limit (necessity _ h)⟩

/-- ST Suppl. 92.3, ad 3 A finite receiving power. -/
theorem greater_intellectual_reach_can_still_have_a_finite_bound
    (earlier later : Nat)
    (increase : earlier < later)
    : earlier < later ∧ (∃ k, later < k) := ⟨increase,⟨later+1,Nat.lt_succ_self _⟩⟩

/-- ST Suppl. 92.3, ad 4 The likeness of a stone. -/
theorem an_amendable_lack_of_presentation_explains_unknown_objects_even_when_the_objects_are_within_capacity
    (Kind : Type)
    (stone : Kind)
    (withinRange presented known : Kind → Prop)
    (caseOfStone : withinRange stone ∧ ¬ presented stone)
    (necessity : ∀ k, known k → presented k)
    : ∃ k, withinRange k ∧ ¬ known k := ⟨stone,caseOfStone.1,fun h => caseOfStone.2 (necessity _ h)⟩

/-- ST Suppl. 92.3, ad 5 Augustine on knowing God. -/
theorem possession_of_the_final_intellectual_good_can_suffice_despite_the_absence_of_a_subordinate_perfection
    (Person : Type)
    (saint : Person)
    (seesGod blessed knowsCreature : Person → Prop)
    (vision : seesGod saint)
    (finality : ∀ p, seesGod p → blessed p)
    (absent : ¬ knowsCreature saint)
    : blessed saint ∧ ¬ knowsCreature saint := ⟨finality _ vision,absent⟩

/-- ST Suppl. 92.3, ad 6 Two limitations of the mirror comparison. -/
theorem a_voluntary_mirror_can_represent_an_item_without_manifesting_it_to_this_observer
    (Kind : Type)
    (item : Kind)
    (represented shown seen : Kind → Prop)
    (reflection : represented item)
    (divineChoice : ¬ shown item)
    (disclosure : ∀ k, seen k → shown k)
    : ∃ k, represented k ∧ ¬ seen k := ⟨item,reflection,fun h => divineChoice (disclosure _ h)⟩

/-- ST Suppl. 92.3, ad 7 Show us the Father and it suffices. -/
theorem satisfaction_by_the_final_object_does_not_distribute_knowledge_over_each_subordinate_good
    (Person Kind : Type)
    (saint : Person)
    (item : Kind)
    (seesGod fulfilled : Person → Prop)
    (knows : Person → Kind → Prop)
    (vision : seesGod saint)
    (satisfaction : ∀ p, seesGod p → fulfilled p)
    (finiteScope : ¬ knows saint item)
    : fulfilled saint ∧ ¬ (∀ k, knows saint k) := ⟨satisfaction _ vision,fun h => finiteScope (h item)⟩

/-- ST Suppl. 92.3, ad 8 Privative ignorance and simple nescience. -/
theorem an_unknown_item_can_be_outside_the_set_of_things_one_is_obliged_to_know
    (Kind : Type)
    (required known : Kind → Prop)
    (perfection : ∀ k, required k → known k)
    (limitation : ∃ k, ¬ known k)
    : ∃ k, ¬ known k ∧ ¬ required k := limitation.elim (fun k missing => ⟨k,missing,fun h => missing (perfection _ h)⟩)

/-- ST Suppl. 92.3, ad 9 Conformity without equality. -/
theorem a_common_kind_of_glory_allows_unequal_degrees_of_brightness_or_knowledge
    (saint christ : Nat)
    (participates : 0 < saint)
    (greater : saint < christ)
    : (0 < saint ∧ 0 < christ) ∧ saint ≠ christ := ⟨⟨participates,Nat.lt_trans participates greater⟩,Nat.ne_of_lt greater⟩

/-- ST Suppl. 92.3, ad 10 The scope of the received ratio. -/
theorem an_essence_representing_everything_can_be_received_under_only_some_of_its_representative_aspects
    (Kind : Type)
    (aspect : Kind)
    (represented received : Kind → Prop)
    (fullness : ∀ k, represented k)
    (limited : ¬ received aspect)
    : ¬ (∀ k, represented k → received k) := fun h => limited (h _ (fullness _))

/-- ST Suppl. 92.3, ad 11 The proportion of agent and possible intellect. -/
theorem the_range_of_a_proportioned_agent_and_patient_does_not_bound_the_range_of_an_incommensurate_agent
    (Kind : Type)
    (extra : Kind)
    (activeNatural passiveNatural divine human : Kind → Prop)
    (natural : ∀ k, activeNatural k ↔ passiveNatural k)
    (excessive : divine extra ∧ ¬ human extra)
    : (∀ k, activeNatural k ↔ passiveNatural k) ∧ ¬ (∀ k, divine k → human k) := ⟨natural,fun h => excessive.2 (h _ excessive.1)⟩

/-- ST Suppl. 92.3, ad 12 Final knowledge and continuing illumination. -/
theorem a_set_of_truths_can_be_completely_known_by_a_stable_illumination_without_all_being_seen_in_the_word
    (Kind : Type)
    (actual inWord communicated known : Kind → Prop)
    (division : ∀ k, actual k → inWord k ∨ communicated k)
    (vision : ∀ k, inWord k → known k)
    (illumination : ∀ k, communicated k → known k)
    (unequalRange : ∃ k, actual k ∧ ¬ inWord k)
    : (∀ k, actual k → known k) ∧ ¬ (∀ k, actual k → inWord k) := ⟨fun k h => (division _ h).elim (vision _) (illumination _),fun all => unequalRange.elim (fun k w => w.2 (all k w.1))⟩

end Aquinas.Supplement
