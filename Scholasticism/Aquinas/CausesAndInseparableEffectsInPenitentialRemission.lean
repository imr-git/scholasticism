import Scholasticism.Aquinas.TheGroundsOfLiabilityAndTheRemnantsOfHabit

namespace Aquinas.CausesAndInseparableEffectsInPenitentialRemission

/-- III.86.6, arg. 1. The first objection treats the divine work of operative grace as excluding any human act which has a role in remission. That excludes penitential acts once they are classified as human. -/
theorem exclusion_of_human_acts_from_all_roles_in_remission_would_exclude_every_act_springing_from_the_virtue_of_penance
    {A : Type}
    (penitential human contributes : A → Prop)
    (virtue : ∀ a, penitential a → human a)
    (exclusion : ∀ a, human a → ¬ contributes a) :
    ∀ a, penitential a → ¬ contributes a := fun a h => exclusion a (virtue a h)

/-- III.86.6, ad 1. I–II.113.6 analyzes justification through the mover, the moved subject and the terminus. The corresponding free movements include faith formed by charity and rejection of sin. Their presence coheres with their being effects of operative grace. -/
theorem operative_grace_can_produce_the_free_rejection_of_sin_alongside_remission_in_the_same_justification
    {P : Type}
    (person : P)
    (justification divineMotion freeMotion arrival infusion faith detestation remission : P → Prop)
    (change : justification person)
    (analysis : ∀ p, justification p → divineMotion p ∧ freeMotion p ∧ arrival p)
    (cause : ∀ p, divineMotion p → infusion p)
    (motion : ∀ p, freeMotion p → faith p ∧ detestation p)
    (terminus : ∀ p, arrival p → remission p) :
    (faith person ∧ detestation person ∧ remission person) ∧ ¬ (∀ p, remission p → ¬ detestation p) := by
  have h := Aquinas.MoralJustification.the_four_elements_follow_from_mover_recipient_and_terminus justification divineMotion freeMotion arrival infusion faith detestation remission person change analysis cause motion terminus
  exact ⟨h.2,fun all => all _ h.2.2.2 h.2.2.1⟩

/-- III.86.6, arg. 2. The rank comparison excludes penitential attribution only if assigning the effect to penance implies assigning it to the named higher virtue as well. -/
theorem an_argument_from_the_rank_of_another_virtue_needs_a_monotonic_rule_for_attribution_of_an_effect
    {V : Type}
    (penance higherVirtue : V)
    (higher : V → V → Prop)
    (attributed : V → Prop)
    (rank : higher higherVirtue penance)
    (absence : ¬ attributed higherVirtue)
    (ascending : ∀ a b, higher a b → attributed b → attributed a) :
    ¬ attributed penance := fun h => absence (ascending _ _ rank h)

/-- III.86.6, ad 2. Aquinas accepts that other virtues are involved. Faith and charity have a more principal role than the directed act of penitence. Their participation defeats an exclusive attribution. -/
theorem the_acts_of_faith_and_penance_in_justification_allow_further_attribution_to_formed_faith_and_charity
    {V : Type}
    (penance faith charity : V)
    (contributes : V → Prop)
    (prior : V → V → Prop)
    (penitence : contributes penance)
    (formed : prior faith penance ∧ prior charity penance)
    (ordering : ∀ x y, prior x y → contributes y → contributes x) :
    contributes penance ∧ contributes faith ∧ contributes charity := ⟨penitence,ordering _ _ formed.1 penitence,ordering _ _ formed.2 penitence⟩

/-- III.86.6, arg. 3. Hebrews 9 supplies the premise of dependence on the Passion. The objection assumes that sacramental form exhausts the routes of dependence for an act of penance. -/
theorem exclusive_access_to_the_passion_through_the_sacramental_form_would_exclude_the_act_of_virtue_as_a_contributing_cause
    {A : Type}
    (act : A)
    (contributes fromPassion formal : A → Prop)
    (dependence : ∀ a, contributes a → fromPassion a)
    (exclusive : ∀ a, fromPassion a → formal a)
    (virtueAct : ¬ formal act) :
    ¬ contributes act := fun h => virtueAct (exclusive _ (dependence _ h))

/-- III.86.6, ad 3. A penitential act can be ordered to the Passion through faith and through its relation to the keys of the Church. Both ways of participating preserve the priority of the Passion. -/
theorem the_penitential_act_can_depend_on_the_passion_by_faith_and_by_its_order_to_the_keys
    {A : Type}
    (act : A)
    (byFaith toKeys fromPassion : A → Prop)
    (interior : byFaith act)
    (ecclesial : toKeys act)
    (faithRoute : ∀ a, byFaith a → fromPassion a)
    (keyRoute : ∀ a, toKeys a → fromPassion a) :
    (byFaith act ∧ fromPassion act) ∧ (toKeys act ∧ fromPassion act) := ⟨⟨interior,faithRoute _ interior⟩,ecclesial,keyRoute _ ecclesial⟩

/-- III.86.6, s. c.. The contrary argument contrasts the interior change with the exterior sacrament of the new law. A historical instance of forgiveness without the latter disproves a universal necessity of its reception. The reply below qualifies the causal inference. -/
theorem a_recipient_before_the_new_law_can_exemplify_the_necessity_of_penitence_without_the_later_exterior_administration
    {P : Type}
    (earlier : P)
    (remitted repents newRite : P → Prop)
    (pardon : remitted earlier)
    (before : ¬ newRite earlier)
    (necessary : ∀ p, remitted p → repents p) :
    (repents earlier ∧ ¬ newRite earlier) ∧ ¬ (∀ p, remitted p → newRite p) := ⟨⟨necessary _ pardon,before⟩,fun all => before (all _ pardon)⟩

/-- III.86.6, ad 4. Aquinas answers his own contrary argument. A penitential act can be required as an inseparable effect of the grace producing remission. Necessity alone leaves the priority of the cause undecided. The Old Law and law of nature had their own sacramental ordering. -/
theorem two_inseparable_effects_of_grace_do_not_by_their_inseparability_make_one_the_principal_cause_of_the_other
    {P : Type}
    (person : P)
    (byGrace pardoned repents : P → Prop)
    (principallyCauses : (P → Prop) → (P → Prop) → Prop)
    (gift : byGrace person)
    (remission : ∀ p, byGrace p ↔ pardoned p)
    (motion : ∀ p, byGrace p → repents p)
    (principal : principallyCauses byGrace pardoned)
    (differentRole : ¬ principallyCauses repents pardoned) :
    (pardoned person ∧ repents person) ∧ (∀ p, pardoned p → repents p) ∧ principallyCauses byGrace pardoned ∧ ¬ principallyCauses repents pardoned := ⟨⟨(remission _).1 gift,motion _ gift⟩,fun p h => motion _ ((remission p).2 h),principal,differentRole⟩

/-- III.86.6, co.. III.84.1 assigned the sensible acts and the minister’s completion to distinct agents. Aquinas now applies that distinction to one sacramental effect, principal on the side of the keys, secondary on the side of the acts ordered to them. -/
theorem a_penitents_actions_and_the_ministers_absolution_can_contribute_to_one_sacrament_through_matter_and_form
    {A : Type}
    (penitent priest : A)
    (movedByGod furnishesActs absolves completes givesMatter materially formally : A → Prop)
    (motion : movedByGod penitent)
    (acts : ∀ p, movedByGod p → furnishesActs p)
    (absolution : absolves priest)
    (office : ∀ p, absolves p → completes p)
    (limit : ¬ givesMatter priest)
    (materialRole : ∀ p, furnishesActs p → materially p)
    (formalRole : ∀ p, completes p → formally p) :
    (materially penitent ∧ formally priest) ∧ ¬ (∀ p, completes p → givesMatter p) := by
  have h := Aquinas.TheActsOfPenanceTheirSignsAndTheirObject.the_agent_of_the_interior_inspiration_and_the_minister_who_completes_the_rite_answer_different_questions penitent priest movedByGod furnishesActs absolves completes givesMatter motion acts absolution office limit
  exact ⟨⟨materialRole _ h.1.1,formalRole _ h.1.2⟩,h.2⟩

end Aquinas.CausesAndInseparableEffectsInPenitentialRemission
