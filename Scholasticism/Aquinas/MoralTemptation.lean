import Scholasticism.Aquinas.MoralDivineCausality

namespace Aquinas.MoralTemptation

/-- I-II.80.1. Proposing an attractive object is insufficient to necessitate the voluntary completion of a sin. -/
theorem temptation_by_persuasion_does_not_necessitate_consent
    {A : Type}
    (suggested consent sin : A → Prop)
    (refusedProposal : A)
    (enticement : suggested refusedProposal)
    (refusal : ¬ consent refusedProposal)
    (completion : ∀ x, sin x → consent x) :
    ¬ (∀ x, suggested x → sin x) := Aquinas.MoralSinCauses.external_suggestion_is_insufficient_without_consent suggested consent sin refusedProposal enticement refusal completion

/-- I-II.80.2. Aquinas attributes an indirect effect on judgment to a proposed image made salient by passion. -/
theorem imaginative_suggestion_can_influence_practical_judgment
    {A : Type}
    (salientImage seemsDesirable invitedToChoose : A → Prop)
    (a : A)
    (imagination : salientImage a)
    (passion : ∀ x, salientImage x → seemsDesirable x)
    (proposal : ∀ x, seemsDesirable x → invitedToChoose x) :
    invitedToChoose a := proposal a (passion a imagination)

/-- I-II.80.3. Either reason is disabled and the act lacks imputation or reason retains a power of resistance. -/
theorem coercion_cannot_make_an_imputable_fault_necessary
    {A : Type}
    (disabled resistsPossible imputable necessitated : A → Prop)
    (a : A)
    (division : disabled a ∨ resistsPossible a)
    (reason : ∀ x, disabled x → ¬ imputable x)
    (freedom : ∀ x, resistsPossible x → ¬ necessitated x) :
    ¬ (imputable a ∧ necessitated a) := by
  intro h
  rcases division with d | r
  · exact reason a d h.1
  · exact freedom a r h.2

/-- I-II.80.4. The disorder of a natural appetite can occasion a fault in the absence of an individual external suggestion. -/
theorem a_remote_general_cause_need_not_directly_suggest_every_fault
    {A : Type}
    (directSuggestion disorderedChoice fault : A → Prop)
    (a : A)
    (appetite : disorderedChoice a)
    (unaided : ¬ directSuggestion a)
    (completion : ∀ x, disorderedChoice x → fault x) :
    ¬ (∀ x, fault x → directSuggestion x) := fun h => unaided (h a (completion a appetite))

end Aquinas.MoralTemptation
