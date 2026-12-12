/-! Disputation XXXVIII.

Substance can have priority over its accidents in explanation even when an accident is the first
thing someone perceives. Temporal priority raises a third question.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXVIII

/-- DM XXXVIII.1, §§2–8. -/
theorem possible_priority_and_coeval_accidents {α : Type u}
    (PresentAt Earlier : α → α → Prop)
    (s a b t u : α)
    (subject_present : PresentAt s t)
    (feature_initially_absent : ¬ PresentAt a t)
    (feature_later_present : PresentAt a u)
    (time_order : Earlier t u)
    (accompanying_feature : ∀ v, PresentAt s v ↔ PresentAt b v) :
    (∃ v w, Earlier v w ∧ PresentAt s v ∧ ¬ PresentAt a v ∧ PresentAt a w) ∧ ¬ (∃ v, PresentAt s v ∧ ¬ PresentAt b v) := by
  exact ⟨⟨t,u,time_order,subject_present,feature_initially_absent,feature_later_present⟩, fun ⟨v,hs,hb⟩ => hb ((accompanying_feature v).mp hs)⟩

/-- DM XXXVIII.2, §§4–12. -/
theorem orders_of_knowing_substance_and_accident {α : Type u}
    (FullyKnowsAsAccidentAt UnderstandsSubstrateAt PerceivesConcreteFeatureAt ApprehendsAt : α → α → α → Prop)
    (i a s t : α)
    (full_knowledge_requires_bearer : ∀ v, FullyKnowsAsAccidentAt i a v → UnderstandsSubstrateAt i s v)
    (perceives_feature : PerceivesConcreteFeatureAt i a t)
    (bearer_not_yet_understood : ¬ UnderstandsSubstrateAt i s t)
    (perception_enables_recognition : ∀ v, PerceivesConcreteFeatureAt i a v → ApprehendsAt i a v) :
    ApprehendsAt i a t ∧ ¬ FullyKnowsAsAccidentAt i a t := by
  exact ⟨perception_enables_recognition t perceives_feature, fun h => bearer_not_yet_understood (full_knowledge_requires_bearer t h)⟩

/-- DM XXXVIII.2, §§4–12. -/
theorem priority_in_a_definition_and_in_experience {α : Type u}
    (AccidentOf DefinitionRequires : α → α → Prop)
    (PerceptuallyLearnsBefore : α → α → α → Prop)
    (a s i : α)
    (accident_has_bearer : AccidentOf a s)
    (definition_requires_bearer : ∀ x y, AccidentOf x y → DefinitionRequires x y)
    (reverse_requirement_absent : ¬ DefinitionRequires s a)
    (order_of_learning : PerceptuallyLearnsBefore i a s) :
    (DefinitionRequires a s ∧ ¬ DefinitionRequires s a) ∧ PerceptuallyLearnsBefore i a s := by
  exact ⟨⟨definition_requires_bearer a s accident_has_bearer,reverse_requirement_absent⟩,order_of_learning⟩

end Suarez.DMXXXVIII
