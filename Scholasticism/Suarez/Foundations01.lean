/-! Arguments from Suárez, Disputation 1. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 1.2 §§12–17, 24–28. Metaphysics asks about features that can be present independently of matter,
    and about features it must study to answer those questions. Being a substance meets the first
    test. Belonging to a particular material species can fail both. -/
theorem proper_aspects_of_metaphysics
    {α : Type u}
    (substanceAspect materialSpecies : α)
    (canBeIndependentOfMatter needed investigated : α → Prop)
    (scope : ∀ x, investigated x ↔ canBeIndependentOfMatter x ∨ needed x)
    (substanceAbstracts : canBeIndependentOfMatter substanceAspect)
    (materialAsSuch : ¬ canBeIndependentOfMatter materialSpecies ∧ ¬ needed materialSpecies)
    : investigated substanceAspect ∧ ¬ investigated materialSpecies := by
  exact ⟨(scope _).mpr (Or.inl substanceAbstracts), fun h => ((scope _).mp h).elim materialAsSuch.1 materialAsSuch.2⟩

/-- DM 1.3 §§9–12. The inquiry into immaterial substances and the inquiry into attributes that apply to
    everything investigate their objects in the same respect. If this respect individuates a
    discipline, they belong to one discipline. Its practitioners can still acquire distinct bodies
    of expertise. -/
theorem unity_of_metaphysics
    {α : Type u} {β : Type v}
    (inquiryIntoImmaterialSubstances inquiryIntoUniversalAttributes : α)
    (respectOfInquiry species : α → β)
    (sameAbstraction : respectOfInquiry inquiryIntoImmaterialSubstances = respectOfInquiry inquiryIntoUniversalAttributes)
    (criterionOfIdentity : ∀ x y, respectOfInquiry x = respectOfInquiry y → species x = species y)
    : ∃ k, species inquiryIntoImmaterialSubstances = k ∧ species inquiryIntoUniversalAttributes = k := by
  exact ⟨species inquiryIntoUniversalAttributes, criterionOfIdentity _ _ sameAbstraction, rfl⟩

/-- DM 1.4 §§2–8, 10, 19–26, 30–34. Metaphysics aims directly at understanding what exists. It can serve
    other disciplines by clarifying their subject matter and defending their principles by reductio.
    This service is compatible with pursuing understanding for its own sake. The systematic study of
    valid inference belongs to logic. -/
theorem contemplation_and_service
    {α : Type u} {β : Type v}
    (metaphysics another : α)
    (immediateAim : α → β)
    (truth : β)
    (aimsAtPractice : α → Prop)
    (defends assists : α → α → Prop)
    (endsInTruth : immediateAim metaphysics = truth)
    (contemplation : ∀ x, immediateAim x = truth → ¬ aimsAtPractice x)
    (defence : defends metaphysics another)
    (help : ∀ x y, defends x y → assists x y)
    : ¬ aimsAtPractice metaphysics ∧ assists metaphysics another := by
  exact ⟨contemplation _ endsInTruth, help _ _ defence⟩

/-- DM 1.4 §§25–33. A metaphysician can defend a first principle by deriving a contradiction from its
    denial. A logician can explain what makes that inference valid. Using an inference and studying
    its form give the two disciplines distinct roles. -/
theorem instruments_of_demonstration
    {α : Type u}
    (metaphysics dialectic reductio : α)
    (employs teachesForm : α → α → Prop)
    (defence : employs metaphysics reductio)
    (method : teachesForm dialectic reductio)
    (dialecticalOffice : ∀ a, teachesForm a reductio → a = dialectic)
    (differentOffices : metaphysics ≠ dialectic)
    : employs metaphysics reductio ∧ teachesForm dialectic reductio ∧ ¬ teachesForm metaphysics reductio := by
  exact ⟨defence, method, fun h => differentOffices (dialecticalOffice _ h)⟩

/-- DM 1.5 §§2–7, 14–15, 26–33, 47–53. Metaphysics pursues truth for its own sake, assesses first
    principles and investigates ultimate causes. These are Suárez’s criteria for theoretical wisdom
    attainable by human reason. A different discipline can have independently evident principles,
    and a particular mathematical conclusion can be more certain to us. -/
theorem metaphysics_as_wisdom
    {α : Type u}
    (metaphysics another : α)
    (truthForItself firstPrinciples firstCauses speculative wise independent subalternated : α → Prop)
    (marks : truthForItself metaphysics ∧ firstPrinciples metaphysics ∧ firstCauses metaphysics)
    (speculation : ∀ x, truthForItself x → speculative x)
    (wisdom : ∀ x, speculative x → firstPrinciples x → firstCauses x → wise x)
    (ownEvidence : independent another)
    (subalternation : ∀ x, subalternated x → ¬ independent x)
    : speculative metaphysics ∧ wise metaphysics ∧ ¬ subalternated another := by
  have h := speculation _ marks.1
  exact ⟨h, wisdom _ h marks.2.1 marks.2.2, fun hs => subalternation _ hs ownEvidence⟩

/-- DM 1.6 §§7–9, 13–14, 31–34. Suárez ranks inquiries by their contribution to the characteristic aim
    of human understanding. Given his ranking of metaphysics within theoretical inquiry and of
    theoretical over practical inquiry for this purpose, transitivity puts metaphysics first. The
    conclusion concerns what it is fitting to seek. Actual preferences can vary. -/
theorem natural_desire_for_wisdom
    {α : Type u}
    (wisdom : α)
    (science speculative : α → Prop)
    (atLeastAsDesirable : α → α → Prop)
    (highestSpeculative : ∀ x, speculative x → atLeastAsDesirable wisdom x)
    (priorityForUnderstanding : ∀ x, science x → ∃ y, speculative y ∧ atLeastAsDesirable y x)
    (transitive : ∀ x y z, atLeastAsDesirable x y → atLeastAsDesirable y z → atLeastAsDesirable x z)
    : ∀ x, science x → atLeastAsDesirable wisdom x := by
  intro x hx
  obtain ⟨y, hy, h⟩ := priorityForUnderstanding x hx
  exact transitive _ _ _ (highestSpeculative _ hy) h

end Suarez
