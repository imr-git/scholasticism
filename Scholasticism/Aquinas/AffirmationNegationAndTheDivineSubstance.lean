import Scholasticism.Aquinas.NamingThroughSignsAndPerfections

namespace Aquinas.Prima

/-- ST I. 13.2, arg. 1 Damascene on the classes of divine name. -/
theorem the_damascene_division_excludes_substantial_signification_if_its_members_exhaust_every_sense_of_a_name
    (Kind : Type)
    (used negative relative accompanies substantial : Kind → Prop)
    (damascene : ∀ n, used n → negative n ∨ relative n ∨ accompanies n)
    (exclusion : ∀ n, (negative n ∨ relative n ∨ accompanies n) → ¬ substantial n)
    : ∀ n, used n → ¬ substantial n := fun n h => exclusion _ (damascene _ h)

/-- ST I. 13.2, arg. 2 Dionysius on the divine processions. -/
theorem a_name_taken_from_a_divine_procession_points_only_to_the_procession_if_origin_exhausts_meaning
    (Kind : Type)
    (used fromProcession signifiesOnlyProcession substantial : Kind → Prop)
    (dionysius : ∀ n, used n → fromProcession n)
    (bridge : ∀ n, fromProcession n → signifiesOnlyProcession n)
    (exclusive : ∀ n, signifiesOnlyProcession n → ¬ substantial n)
    : ∀ n, used n → ¬ substantial n := fun n h => exclusive _ (bridge _ (dionysius _ h))

/-- ST I. 13.2, arg. 3 Reference and the ordinary knower. -/
theorem concluding_that_a_name_cannot_signify_substance_requires_substantial_reference_to_entail_essential_knowledge
    (Kind : Type)
    (substantial : Kind → Prop)
    (knowsEssence : Prop)
    (limitation : ¬ knowsEssence)
    (bridge : ∀ n, substantial n → knowsEssence)
    : ¬ (∃ n, substantial n) := fun ⟨n,h⟩ => limitation (bridge _ h)

/-- ST I. 13.2, s. c. Augustine on divine simplicity. -/
theorem identity_of_strength_wisdom_and_being_in_god_supplies_substantial_predications
    (Kind : Type)
    (wisdom strength being : Kind)
    (inGod : Kind → Kind)
    (substantial : Kind → Prop)
    (simplicity : inGod wisdom = inGod being ∧ inGod strength = inGod being)
    (predication : ∀ n, inGod n = inGod being → substantial n)
    : substantial wisdom ∧ substantial strength := ⟨predication _ simplicity.1,predication _ simplicity.2⟩

/-- ST I. 13.2, co. Goodness, body and prime matter. -/
theorem creating_every_kind_of_thing_cannot_be_sufficient_for_predicating_every_created_kind_of_the_creator
    (Kind : Type)
    (body goodness : Kind)
    (caused excludesBarePotency predicable : Kind → Prop)
    (effects : caused goodness ∧ caused body)
    (exclusionTest : excludesBarePotency body)
    (divine : ¬ predicable body)
    : ¬ (∀ n, caused n → predicable n) ∧ ¬ (∀ n, excludesBarePotency n → predicable n) := ⟨fun all => divine (all _ effects.2),fun all => divine (all _ exclusionTest)⟩

/-- ST I. 13.2, co. Why medicine is called healthy. -/
theorem a_purely_causative_sense_reverses_the_priority_aquinas_assigns_to_the_perfection
    (Kind : Type)
    (goodness life : Kind)
    (merelyCausal secondary primary speakerAffirms intrinsic : Kind → Prop)
    (medicineAnalogy : ∀ n, merelyCausal n → secondary n)
    (order : primary goodness)
    (excludes : ∀ n, primary n → ¬ secondary n)
    (utterance : speakerAffirms life)
    (intended : ∀ n, speakerAffirms n → intrinsic n)
    : ¬ merelyCausal goodness ∧ intrinsic life := ⟨fun h => excludes _ order (medicineAnalogy _ h),intended _ utterance⟩

/-- ST I. 13.2, co. From a received perfection to its eminent cause. -/
theorem the_pure_perfection_of_an_effect_is_predicable_of_its_first_cause_under_the_assumed_causal_likeness
    (Person Kind : Type)
    (god creature : Person)
    (goodness : Kind)
    (made : Person → Prop)
    (causes : Person → Person → Prop)
    (has eminent : Person → Kind → Prop)
    (nameFits : Kind → Prop)
    (effect : made creature ∧ has creature goodness)
    (first : ∀ x, made x → causes god x)
    (likeness : ∀ c x k, causes c x → has x k → has c k ∨ eminent c k)
    (speech : ∀ k, (has god k ∨ eminent god k) → nameFits k)
    : nameFits goodness := speech _ (perfections_present_in_first_cause Person Kind god made causes has eminent first likeness _ _ effect.1 effect.2)

/-- ST I. 13.2, co. The reading attributed to Rabbi Moses. -/
theorem maimonides_negative_reading_permits_an_inference_from_life_to_exclusion_of_inanimacy
    (Person : Type)
    (god element : Person)
    (calledLiving inanimate : Person → Prop)
    (name : calledLiving god)
    (reading : ∀ x, calledLiving x → ¬ inanimate x)
    (elementCase : inanimate element)
    : ¬ inanimate god ∧ god ≠ element := ⟨reading _ name,fun e => reading _ name (e.symm ▸ elementCase)⟩

/-- ST I. 13.2, ad 1 What Damascene’s denial excludes. -/
theorem imperfect_signification_can_reach_the_divine_subject_without_a_definition_of_its_nature
    (Kind : Type)
    (wisdom : Kind)
    (refersToSubstance expressesDefinition : Kind → Prop)
    (reference : refersToSubstance wisdom)
    (excess : ¬ expressesDefinition wisdom)
    : ¬ (∀ n, refersToSubstance n → expressesDefinition n) := fun all => excess (all _ reference)

/-- ST I. 13.2, ad 2 The naming story about a stone. -/
theorem something_that_hurts_a_foot_without_being_a_stone_disproves_the_proposed_equivalence_of_meaning
    (Kind : Type)
    (obstacle : Kind)
    (hurtsFoot stone : Kind → Prop)
    (caseGiven : hurtsFoot obstacle ∧ ¬ stone obstacle)
    : ¬ (∀ x, hurtsFoot x ↔ stone x) := fun all => caseGiven.2 ((all _).1 caseGiven.1)

/-- ST I. 13.2, ad 3 How creaturely representation reaches the subject. -/
theorem a_name_can_signify_the_substance_as_represented_in_an_effect_without_comprehending_it_in_itself
    (Kind : Type)
    (word effect god : Kind)
    (namesThrough represents refers : Kind → Kind → Prop)
    (understoodInItself : Kind → Prop)
    (term : namesThrough word effect)
    (participation : represents effect god)
    (referenceRule : ∀ n e x, namesThrough n e → represents e x → refers n x)
    (limitation : ¬ understoodInItself god)
    : refers word god ∧ ¬ understoodInItself god := ⟨referenceRule _ _ _ term participation,limitation⟩

end Aquinas.Prima
