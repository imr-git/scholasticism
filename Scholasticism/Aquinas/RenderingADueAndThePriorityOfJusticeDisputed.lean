import Scholasticism.Aquinas.PassionExternalOperationAndEqualityDisputed

namespace Aquinas.RenderingADueAndThePriorityOfJusticeDisputed

/-- II-II.58.11, arg. 1. The objector appeals to Augustine’s attribution of relief to justice. It supposes that the gift is genuinely gratuitous and distinguishes it from restoring an existing due. -/
theorem relieving_misery_from_ones_own_possessions_challenges_the_claim_that_every_work_associated_with_justice_returns_an_existing_claim
    {A : Type}
    (associatedWithJustice returnsDue : A → Prop)
    (relief : A)
    (augustine : associatedWithJustice relief)
    (gift : ¬ returnsDue relief) :
    ¬ (∀ a, associatedWithJustice a → returnsDue a) := fun h => gift (h relief augustine)

/-- II-II.58.11, arg. 2. The objection treats liberal giving of one’s own as a counterinstance to a characterization of every act associated with justice as payment of a debt. -/
theorem ciceros_association_of_beneficence_with_justice_gives_another_instance_outside_strict_repayment_under_the_objectors_reading
    {A : Type}
    (liberalGift associatedWithJustice strictRepayment : A → Prop)
    (gift : A)
    (beneficence : liberalGift gift ∧ ¬ strictRepayment gift)
    (cicero : ∀ a, liberalGift a → associatedWithJustice a) :
    ∃ a, associatedWithJustice a ∧ ¬ strictRepayment a := ⟨gift, cicero gift beneficence.1, beneficence.2⟩

/-- II-II.58.11, arg. 3. The objection gives preventing unjust acts as a kind of conduct beyond the proposed narrow interpretation of giving another their own. -/
theorem restricting_rendering_a_due_to_transfers_of_goods_would_omit_the_duty_to_refrain_from_injuring_another
    {A : Type}
    (requiredByJustice transfersGoods : A → Prop)
    (restraint : A)
    (negativeDuty : requiredByJustice restraint)
    (noTransfer : ¬ transfersGoods restraint) :
    ¬ (∀ a, requiredByJustice a → transfersGoods a) := fun h => noTransfer (h restraint negativeDuty)

/-- II-II.58.11, s. c.. The contrary combines rendering what is each person’s own with renouncing an unjust claim to another’s goods for one’s own advantage. -/
theorem ambroses_requirement_of_guarding_common_equity_excludes_appropriating_anothers_due_for_personal_gain
    {A : Type}
    (appropriatesAnother preservesEquity ambrosianJustice : A → Prop)
    (claim : A)
    (appropriation : appropriatesAnother claim)
    (conflict : ∀ a, appropriatesAnother a → ¬ preservesEquity a)
    (ambrose : ∀ a, ambrosianJustice a → preservesEquity a) :
    ¬ ambrosianJustice claim := fun h => conflict claim appropriation (ambrose claim h)

/-- II-II.58.11, ad 1. Aquinas assigns relief immediately to mercy and mediately to justice. The earlier example of relief offered in satisfaction supplies a worked instance of such a double attribution. -/
theorem a_work_moved_by_mercy_can_be_referred_to_justice_through_a_further_ordering
    {A H E : Type}
    (elicitedBy commandedBy : A → H → Prop)
    (directedTo : A → E → Prop)
    (commandsEnd : H → E → Prop)
    (alms : A)
    (mercy justice : H)
    (satisfaction : E)
    (relief : elicitedBy alms mercy)
    (endOfAct : directedTo alms satisfaction)
    (authority : commandsEnd justice satisfaction)
    (direction : ∀ a v e, directedTo a e → commandsEnd v e → commandedBy a v) :
    elicitedBy alms mercy ∧ commandedBy alms justice := Aquinas.AlmsAndTheWorksOfMercyDisputed.an_act_elicited_by_mercy_can_be_directed_to_satisfaction_by_another_virtue elicitedBy commandedBy directedTo commandsEnd alms mercy justice satisfaction relief endOfAct authority direction

/-- II-II.58.11, ad 2. The reply refers to the preceding answer. The model follows the two-step attribution from a liberal action through the affiliated virtue to justice. -/
theorem referring_liberality_to_justice_as_its_principal_virtue_leaves_liberality_with_its_own_act
    {A V : Type}
    (properTo ascribedTo : A → V → Prop)
    (affiliatedTo : V → V → Prop)
    (gift : A)
    (liberality justice : V)
    (giving : properTo gift liberality)
    (affiliation : affiliatedTo liberality justice)
    (attribution : ∀ a v w, properTo a v → affiliatedTo v w → ascribedTo a w) :
    properTo gift liberality ∧ ascribedTo gift justice := ⟨giving, attribution gift liberality justice giving affiliation⟩

/-- II-II.58.11, ad 3. Aquinas explains the extension of gain, loss and rendering what is due from exchange to otherwise dissimilar matters by reference to excess and defect. -/
theorem a_term_first_used_in_exchange_can_extend_by_the_same_relation_of_excess_to_a_different_kind_of_injury
    {A : Type}
    (exchange excess calledGain : A → Prop)
    (injury : A)
    (outsideExchange : ¬ exchange injury)
    (excessInCase : excess injury)
    (extendedUsage : ∀ a, excess a → calledGain a) :
    calledGain injury ∧ ¬ exchange injury := ⟨extendedUsage injury excessInCase, outsideExchange⟩

/-- II-II.58.12, arg. 1. The objection ranks the liberal gift above strict repayment on the proposed ground that the former gives from the donor’s own. -/
theorem ranking_virtues_only_by_whether_the_giver_donates_personal_goods_yields_the_objectors_preference_for_liberality
    {V : Type}
    (givesOwn strictlyRenders ranksAbove : V → Prop)
    (liberality justice : V)
    (liberalAct : givesOwn liberality)
    (justAct : strictlyRenders justice)
    (criterion : ∀ v, givesOwn v → ranksAbove v)
    (comparison : ∀ v, strictlyRenders v → ¬ ranksAbove v) :
    ranksAbove liberality ∧ ¬ ranksAbove justice := ⟨criterion liberality liberalAct, comparison justice justAct⟩

/-- II-II.58.12, arg. 2. The objection uses Aristotle’s description of magnanimity as an ornament of virtues with a proposed universal ranking rule. -/
theorem the_claim_that_every_ornament_is_nobler_than_what_it_adorns_would_rank_magnanimity_above_justice
    {V : Type}
    (adorns ranksAbove : V → V → Prop)
    (magnanimity justice : V)
    (ethics : adorns magnanimity justice)
    (proposedRule : ∀ v w, adorns v w → ranksAbove v w) :
    ranksAbove magnanimity justice := proposedRule magnanimity justice ethics

/-- II-II.58.12, arg. 3. The objection argues from fortitude’s dealing with dangers of death to its superiority under a difficulty-only criterion. -/
theorem using_difficulty_as_the_sole_ranking_measure_would_place_fortitude_above_justice_on_the_objectors_comparison
    {V : Type}
    (harder nobler : V → V → Prop)
    (fortitude justice : V)
    (comparison : harder fortitude justice)
    (proposedRule : ∀ v w, harder v w → nobler v w) :
    nobler fortitude justice := proposedRule fortitude justice comparison

/-- II-II.58.12, s. c.. The contrary cites Cicero on the conspicuous excellence of justice and on good people receiving that name through it. The theorem models the attribution of the name. -/
theorem ciceros_description_of_good_people_by_justice_connects_the_virtues_excellence_with_their_dealings_with_others
    {P : Type}
    (just calledGood : P → Prop)
    (person : P)
    (virtue : just person)
    (cicero : ∀ p, just p → calledGood p) :
    just person ∧ calledGood person := ⟨virtue, cicero person virtue⟩

/-- II-II.58.12, ad 1. Aquinas says liberality builds on justice preserving what belongs to each person. The prior proof from almsgiving supplies a case where respecting title limits a proposed gift. -/
theorem a_debt_of_restitution_limits_what_a_person_can_offer_as_a_gratuitous_gift_of_their_own
    {G : Type}
    (owedInRestitution disposableAsOwn ownAlms : G → Prop)
    (goods : G)
    (restitution : owedInRestitution goods)
    (title : ∀ g, owedInRestitution g → ¬ disposableAsOwn g)
    (giving : ∀ g, ownAlms g → disposableAsOwn g) :
    ¬ ownAlms goods := Aquinas.CharityAndAlms.a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms owedInRestitution disposableAsOwn ownAlms goods restitution title giving

/-- II-II.58.12, ad 2. Aquinas grants that magnanimity enhances a just work and adds that without justice it would lack the character of virtue. -/
theorem an_ornament_that_presupposes_justice_as_a_condition_of_virtue_cannot_establish_its_independence_from_justice
    {A : Type}
    (magnanimousAsVirtue just : A → Prop)
    (deed : A)
    (dependence : ∀ a, magnanimousAsVirtue a → just a)
    (injustice : ¬ just deed) :
    ¬ magnanimousAsVirtue deed := fun h => injustice (dependence deed h)

/-- II-II.58.12, ad 3. Aquinas contrasts difficulty of matter with extent of social usefulness in peace and war. The formalization states the scope of that comparison within this passage. -/
theorem greater_difficulty_in_one_setting_does_not_entail_the_same_range_of_usefulness_to_others
    {S : Type}
    (justiceUseful fortitudeUsefulInComparison : S → Prop)
    (peace war : S)
    (scopeOfJustice : justiceUseful peace ∧ justiceUseful war)
    (contrast : ¬ fortitudeUsefulInComparison peace) :
    justiceUseful war ∧ ¬ (∀ s, justiceUseful s → fortitudeUsefulInComparison s) := ⟨scopeOfJustice.2, fun h => contrast (h peace scopeOfJustice.1)⟩

end Aquinas.RenderingADueAndThePriorityOfJusticeDisputed
