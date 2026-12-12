import Scholasticism.Lombard.FallAndGrace
namespace Lombard

/-- II.30.1–15. Distinguish an inherited inclination from an infant’s performance of a copied act. -/
theorem infant_case_excludes_transmission_by_imitation_alone {Human : Type}
    (infant : Human)
    (inherits imitates actsPersonally : Human → Prop)
    (originalDisorder : inherits infant)
    (noAct : ¬ actsPersonally infant)
    (imitation : ∀ p, imitates p → actsPersonally p) :
    (∃ p, inherits p ∧ ¬ imitates p) ∧ ¬ (∀ p, inherits p → imitates p) := by
  have noImitation := fun h => noAct (imitation infant h)
  exact ⟨⟨infant, originalDisorder, noImitation⟩, fun rule => noImitation (rule infant originalDisorder)⟩

/-- II.31.1–7. The setup distinguishes bodily transmission from the seat of liability. -/
theorem bodily_condition_is_not_itself_a_culpable_subject {Subject : Type}
    (flesh : Subject)
    (causalCondition rational guilty : Subject → Prop)
    (corruption : causalCondition flesh)
    (beforeAnimation : ¬ rational flesh)
    (seat : ∀ x, guilty x → rational x) :
    ∃ x, causalCondition x ∧ ¬ guilty x := by
  exact ⟨flesh, corruption, fun h => beforeAnimation (seat flesh h)⟩

/-- II.32.1–8. Augustine’s two senses of remission block the inference from remaining inclination to guilt. -/
theorem postbaptismal_inclination_can_remain_without_liability {Person : Type}
    (baptizedPerson : Person)
    (inclined remitted liable : Person → Prop)
    (remaining : inclined baptizedPerson)
    (baptism : remitted baptizedPerson)
    (release : ∀ p, remitted p → ¬ liable p) :
    ¬ (∀ p, inclined p → liable p) := by
  exact fun rule => release baptizedPerson baptism (rule baptizedPerson remaining)

/-- II.33.1–5. Jerome reads the qualification in Exodus alongside Ezekiel. -/
theorem visited_parental_fault_requires_the_childs_own_imitation {Person : Type}
    (child : Person)
    (hatesGod visitedForImitation parentSinned : Person → Prop)
    (ancestry : parentSinned child)
    (innocence : ¬ hatesGod child)
    (qualification : ∀ p, visitedForImitation p → hatesGod p) :
    parentSinned child ∧ ¬ visitedForImitation child := by
  exact ⟨ancestry, fun h => innocence (qualification child h)⟩

/-- II.34.1–5. A defect is indexed to a good naturally due to that very subject. -/
theorem corruption_requires_a_good_of_the_subject {Subject Good : Type}
    (corrupt : Subject → Prop)
    (naturallyDue lost : Subject → Good → Prop)
    (privation : ∀ s, corrupt s → ∃ g, naturallyDue s g ∧ lost s g) :
    ∀ s, (∀ g, ¬ naturallyDue s g) → ¬ corrupt s := by
  intro s deprived defect
  obtain ⟨g, due, _⟩ := privation s defect
  exact deprived g due

/-- II.35.1–6. Formalize the privation analysis presented among the competing accounts. -/
theorem existing_act_can_lack_its_due_order {Act : Type}
    (wrong : Act)
    (performed conforms rightlyOrdered : Act → Prop)
    (deed : performed wrong)
    (breach : ¬ conforms wrong)
    (rule : ∀ a, rightlyOrdered a → conforms a) :
    ∃ a, performed a ∧ ¬ rightlyOrdered a := by
  exact ⟨wrong, deed, fun h => breach (rule wrong h)⟩

/-- II.36.1–6. The qualification of sin specifies an antecedent offense. -/
theorem first_sin_cannot_punish_an_earlier_sin {Act : Type}
    (first : Act)
    (sin penaltyForSin : Act → Prop)
    (earlier : Act → Act → Prop)
    (initial : ∀ a, sin a → ¬ earlier a first)
    (antecedent : ∀ a, penaltyForSin a → ∃ b, sin b ∧ earlier b a) :
    ¬ penaltyForSin first := by
  intro penal
  obtain ⟨b, fault, before⟩ := antecedent first penal
  exact initial b fault before

/-- II.37.1–2. Distinguish the positive act and its disorder before comparing the accounts. -/
theorem authorship_of_being_does_not_transfer_to_moral_defect {Deed : Type}
    (act : Deed)
    (givesBeing authorsDisorder : Deed → Prop)
    (positiveAct : givesBeing act)
    (defect : ¬ authorsDisorder act) :
    ¬ (∀ d, givesBeing d → authorsDisorder d) := by
  exact fun transfer => defect (transfer act positiveAct)

end Lombard
