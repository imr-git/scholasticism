import Scholasticism.Aquinas.JusticeAndRight

namespace Aquinas.JusticeAsVirtue

/-- II-II.58.1, co.. Aquinas reads the juristic definition as referring to a habit of constant and enduring will, which an isolated outwardly correct payment does not establish. -/
theorem a_single_delivery_need_not_establish_a_stable_will_to_render_what_is_due
    {P : Type}
    (paysOnOccasion stableChoice habitOfJustice : P → Prop)
    (agent : P)
    (payment : paysOnOccasion agent)
    (unstable : ¬ stableChoice agent)
    (habit : ∀ p, habitOfJustice p → stableChoice p) :
    paysOnOccasion agent ∧ ¬ habitOfJustice agent := ⟨payment, fun h => unstable (habit agent h)⟩

/-- II-II.58.2, co.. The order among powers of one person differs from strict justice toward another person, explaining the metaphorical extension. -/
theorem different_parts_of_one_agent_do_not_supply_two_distinct_persons
    {F P : Type}
    (bearer : F → P)
    (reason appetite : F)
    (person : P)
    (first : bearer reason = person)
    (second : bearer appetite = person) :
    ¬ (bearer reason ≠ bearer appetite) := fun h => h (first.trans second.symm)

/-- II-II.58.3, co.. Aquinas assesses the agent’s work by its conformity to reason in the relation to another, a premise bearing on justice as a virtue. -/
theorem giving_the_other_person_what_is_due_makes_the_operation_good
    {A : Type}
    (rendersDue accordsWithReason goodOperation : A → Prop)
    (deed : A)
    (payment : rendersDue deed)
    (rationalOrder : ∀ a, rendersDue a → accordsWithReason a)
    (criterion : ∀ a, accordsWithReason a → goodOperation a) :
    goodOperation deed := criterion deed (rationalOrder deed payment)

/-- II-II.58.4, co.. An appetite confined to particular sensible objects cannot as such grasp the comparison of one person’s due with another’s performance. -/
theorem a_relational_object_requires_the_appetite_informed_by_reason
    {P O : Type}
    (reaches : P → O → Prop)
    (sensible : O → Prop)
    (senseAppetite : P)
    (dueRelation : O)
    (rangeOfSense : ∀ x, reaches senseAppetite x → sensible x)
    (comparison : ¬ sensible dueRelation) :
    ¬ reaches senseAppetite dueRelation := fun h => comparison (rangeOfSense dueRelation h)

/-- II-II.58.5, co.. Since a community’s law can order diverse actions to a shared end, the act appropriate to a particular virtue can also express legal justice. -/
theorem legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good
    {A V : Type}
    (properTo : A → V → Prop)
    (servesCommonGood legalJustice : A → Prop)
    (act : A)
    (virtue : V)
    (particularOffice : properTo act virtue)
    (endOfLaw : servesCommonGood act)
    (direction : ∀ a, servesCommonGood a → legalJustice a) :
    properTo act virtue ∧ legalJustice act := ⟨particularOffice, direction act endOfLaw⟩

/-- II-II.58.6, co.. The commanding virtue and the virtue whose act it directs can concern one deed under formally distinct ends. -/
theorem generality_of_direction_need_not_be_identity_of_every_habit
    {V E : Type}
    (formalEnd : V → E)
    (legalJustice particularVirtue : V)
    (endsDiffer : formalEnd legalJustice ≠ formalEnd particularVirtue) :
    legalJustice ≠ particularVirtue := fun h => endsDiffer (congrArg formalEnd h)

/-- II-II.58.7, co.. A matter can concern what is due to an individual while a further ordering relates the act to a community. -/
theorem the_good_of_one_other_person_has_a_distinct_relation_to_action
    {A P G : Type}
    (dueTo : A → P)
    (commonAim : A → G)
    (first second : A)
    (sharedGood : commonAim first = commonAim second)
    (individualClaims : dueTo first ≠ dueTo second) :
    ¬ (∀ a b, commonAim a = commonAim b → dueTo a = dueTo b) := fun h => individualClaims (h first second sharedGood)

/-- II-II.58.8, co.. An external transfer has the other person as recipient and so provides a proper subject matter for particular justice. -/
theorem external_operations_can_order_one_person_immediately_to_another
    {A P : Type}
    (transfersTo ordersToOther : A → P → Prop)
    (transaction : A)
    (recipient : P)
    (transfer : transfersTo transaction recipient)
    (relation : ∀ a p, transfersTo a p → ordersToOther a p) :
    ∃ a, transfersTo a recipient ∧ ordersToOther a recipient := ⟨transaction, transfer, relation transaction recipient transfer⟩

/-- II-II.58.9, co.. A change of feeling can occur while what is owed to another remains fixed, distinguishing the subject matter of particular justice. -/
theorem an_inward_passion_need_not_alter_an_external_due
    {S G D : Type}
    (due : S → G)
    (feeling : S → D)
    (first second : S)
    (debt : due first = due second)
    (passion : feeling first ≠ feeling second) :
    ¬ (∀ x y, due x = due y → feeling x = feeling y) := fun h => passion (h first second debt)

/-- II-II.58.10, co. A like-unit repayment meets the external mean exactly when it is neither a shortfall nor an excess. -/
theorem the_external_mean_is_neither_excess_nor_defect (due delivered : Nat) :
    JusticeAndRight.MeetsDue due delivered ↔ ¬ delivered < due ∧ ¬ due < delivered := by
  unfold JusticeAndRight.MeetsDue
  omega

/-- II-II.58.11, co.. The specific act of justice is individuated by what belongs to whom, a relation that cannot be read off simply from the ability to distribute a thing. -/
theorem the_relevant_recipient_is_the_person_to_whom_the_thing_is_due
    {P G : Type}
    (dueTo deliveredTo : G → P → Prop)
    (rightRecipient : P)
    (goods : G)
    (debt : dueTo goods rightRecipient)
    (fulfillment : ∀ g p, dueTo g p → deliveredTo g p) :
    ∃ p, dueTo goods p ∧ deliveredTo goods p := ⟨rightRecipient, debt, fulfillment goods rightRecipient debt⟩

/-- II-II.58.12, co.. Aquinas distinguishes a virtue’s good within its bearer from the additional good that the just deed secures for a neighbor. -/
theorem benefiting_another_gives_particular_justice_a_distinct_excellence
    {A P : Type}
    (ordersAgent goodBeyondAgent : A → Prop)
    (benefits : A → P → Prop)
    (act : A)
    (neighbor : P)
    (virtue : ordersAgent act)
    (benefit : benefits act neighbor)
    (extension : ∀ a p, benefits a p → goodBeyondAgent a) :
    ordersAgent act ∧ goodBeyondAgent act := ⟨virtue, extension act neighbor benefit⟩

end Aquinas.JusticeAsVirtue
