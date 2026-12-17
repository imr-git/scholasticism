universe u v

namespace Aquinas.Appendix.InheritedLoss

/-- The two modes of penalty considered in the appendix's argument. -/
inductive Penalty (Good : Type u) where
  | loss : Good → Penalty Good
  | sensible : Penalty Good

/-- App. 2.1. Proportion links a penalty of loss to the end of a missing gift.
    Personal sensible punishment requires a fault of personal operation.
    Both restrictions are substantive premises in the compiler's argument. -/
theorem penalty_proportionate_to_inherited_loss {Good : Type u} {Gift : Type v}
    (vision : Good) (originalJustice : Gift) (endOf : Gift → Good)
    (deprived : Gift → Prop) (due : Penalty Good → Prop) (personalFault : Prop)
    (scope : ∀ g, due (.loss g) → ∃ gift, deprived gift ∧ endOf gift = g)
    (onlyGift : ∀ gift, deprived gift → gift = originalJustice)
    (missing : deprived originalJustice) (target : endOf originalJustice = vision)
    (lossOfEnd : ∀ gift, deprived gift → due (.loss (endOf gift)))
    (sensibleRequiresAct : due .sensible → personalFault) (inheritedOnly : ¬ personalFault) :
    ∀ p, due p ↔ p = .loss vision := by
  intro p
  constructor
  · intro hp
    cases p with
    | loss g =>
      obtain ⟨gift, absent, hg⟩ := scope g hp
      have same := onlyGift gift absent
      exact congrArg Penalty.loss (hg.symm.trans ((congrArg endOf same).trans target))
    | sensible => exact (inheritedOnly (sensibleRequiresAct hp)).elim
  · intro hp
    subst p
    exact target ▸ lossOfEnd originalJustice missing

/-- App. 2.1, ad 5. Failure to suffer can have two explanations. A body's
    passive capacity without the appropriate exterior agent is insufficient
    for an actual passion. This is distinct from lacking passive capacity. -/
theorem passibility_without_an_acting_cause :
    ∃ (capacity externalCause suffers : Bool → Prop),
      (∀ b, suffers b ↔ capacity b ∧ externalCause b) ∧
      (capacity false ∧ ¬ externalCause false ∧ ¬ suffers false) ∧
      (¬ capacity true ∧ ¬ suffers true) := by
  refine ⟨fun b => b = false, fun _ => False, fun _ => False, ?_,
    ⟨rfl, id, id⟩, ⟨by decide, id⟩⟩
  intro b
  simp

/-- App. 2.2, corpus, the account defended as the third opinion. The child
    may know of the loss. For an agent of right reason, grief over a lost
    good presupposes a proportion to it; the text specifies the relevant
    proportion by natural endowment or capacity for one's own meritorious act. -/
theorem knowledge_of_loss_without_grief {Good : Type u} {vision : Good}
    (knownAbsent grieved aptitude natural personal : Good → Prop)
    (knowledge : knownAbsent vision) (measure : ∀ g, grieved g → aptitude g)
    (basis : ∀ g, aptitude g → natural g ∨ personal g)
    (supernatural : ¬ natural vision) (noPersonalAct : ¬ personal vision) :
    knownAbsent vision ∧ ¬ grieved vision := by
  refine ⟨knowledge, fun hg => ?_⟩
  exact (basis vision (measure vision hg)).elim supernatural noPersonalAct

/-- App. 2.2, rejoinder concerning baptism by another. A gift available
    through another's action does not as such establish either natural
    entitlement or the recipient's capacity for a meritorious act. -/
theorem reception_by_another_does_not_entail_personal_aptitude :
    ∃ (receivedByAnother naturallyDue ownAct : Bool → Prop),
      receivedByAnother true ∧ ¬ naturallyDue true ∧ ¬ ownAct true ∧
      (∀ x, ownAct x → ¬ receivedByAnother x) := by
  refine ⟨fun x => x = true, fun _ => False, fun x => x = false,
    rfl, id, by decide, ?_⟩
  intro x hx
  subst x
  exact Bool.noConfusion

/-- App. 2.2, ad 5 in the local edition. The loss of glorious union does
    not entail total absence from God. Participation in natural goods gives
    a distinct respect in which the soul remains united to him. -/
theorem two_respects_of_union {Respect : Type u} (natural glory : Respect)
    (united : Respect → Prop) (sharesNaturalGoods : Prop)
    (participates : sharesNaturalGoods) (byParticipation : sharesNaturalGoods → united natural)
    (loss : ¬ united glory) :
    natural ≠ glory ∧ ¬ (∀ r, ¬ united r) := by
  have stillUnited := byParticipation participates
  exact ⟨fun h => loss (h ▸ stillUnited), fun absent => absent natural stillUnited⟩

end Aquinas.Appendix.InheritedLoss
