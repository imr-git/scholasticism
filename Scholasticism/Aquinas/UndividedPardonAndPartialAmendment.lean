import Scholasticism.Aquinas.MoralSinGravity
import Scholasticism.Aquinas.MoralJustification
import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments
import Scholasticism.Aquinas.ThePowerToPardonAndTheChangeOfWill

namespace Aquinas.UndividedPardonAndPartialAmendment

/-- III.86.3, arg. 1. The objection interprets the rain of Amos 4 as remission. It can use the same city as a witness only under a link from reform in one vice to remission of that fault. -/
theorem the_partly_watered_city_would_exemplify_partial_pardon_if_abandoning_an_act_were_its_pardon
    {F : Type}
    (abandoned retained : F)
    (stopped stillPractises pardoned : F → Prop)
    (reform : stopped abandoned)
    (persistence : stillPractises retained)
    (interpretation : ∀ f, stopped f → pardoned f)
    (obstacle : ∀ f, stillPractises f → ¬ pardoned f) :
    (pardoned abandoned ∧ ¬ pardoned retained) ∧ abandoned ≠ retained := by
  have p := interpretation _ reform
  have n := obstacle _ persistence
  exact ⟨⟨p,n⟩,fun eq => n (eq ▸ p)⟩

/-- III.86.3, ad 1. Lombard IV.15 c.3 distinguishes abandonment of an act from pardon of its guilt. The Summa adds explicitly that divine help can reach the first effect without yet reaching the second. -/
theorem cessation_under_divine_help_can_be_real_while_pardon_is_absent_in_the_case_of_the_partly_watered_city
    {F : Type}
    (abandoned retained : F)
    (formerlyPractised stillPractises pardoned aided : F → Prop)
    (wholeConversion : Prop)
    (past : formerlyPractised abandoned)
    (cessation : ¬ stillPractises abandoned)
    (attachment : stillPractises retained)
    (integrity : wholeConversion → ¬ stillPractises retained)
    (condition : ∀ f, pardoned f → wholeConversion)
    (aid : ∀ f, formerlyPractised f → ¬ stillPractises f → aided f) :
    (aided abandoned ∧ ¬ pardoned abandoned) ∧ abandoned ≠ retained := by
  obtain ⟨h,different⟩ := Lombard.the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense abandoned retained formerlyPractised stillPractises pardoned wholeConversion past cessation attachment integrity condition
  exact ⟨⟨aid _ h.1 h.2.1,h.2.2⟩,different⟩

/-- III.86.3, arg. 2. The objector reads fides as Christian belief and takes relief under a penalty for a remission received alongside unbelief. Both identifications enter its result. -/
theorem ambroses_statement_about_relief_would_supply_a_counterexample_if_absent_faith_meant_unbelief_and_relief_signified_pardon
    {P : Type}
    (person : P)
    (lacksFides relieved unbelieving pardoned : P → Prop)
    (ambrose : lacksFides person ∧ relieved person)
    (firstReading : ∀ p, lacksFides p → unbelieving p)
    (secondReading : ∀ p, relieved p → pardoned p) :
    ∃ p, unbelieving p ∧ pardoned p := ⟨person,firstReading _ ambrose.1,secondReading _ ambrose.2⟩

/-- III.86.3, ad 2. Aquinas supplies the reading of fides as awareness of the particular fault. Augustine’s exposition of John 15 concerns disbelief in Christ. The distinction of faith and awareness agrees with Lombard IV.15 c.3. -/
theorem the_sufferer_who_lacks_awareness_of_a_fault_can_retain_faith_in_christ_and_receive_relief
    {P : Type}
    (sufferer : P)
    (faith aware bearsPatiently acceptsAsPossible relieving : P → Prop)
    (trust : faith sufferer)
    (unrecognized : ¬ aware sufferer)
    (humble : bearsPatiently sufferer)
    (possible : acceptsAsPossible sufferer)
    (satisfaction : ∀ p, bearsPatiently p → acceptsAsPossible p → relieving p) :
    (faith sufferer ∧ ¬ aware sufferer ∧ relieving sufferer) ∧ ¬ (∀ p, relieving p → aware p) := Lombard.humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault sufferer faith aware bearsPatiently acceptsAsPossible relieving trust unrecognized humble possible satisfaction

/-- III.86.3, arg. 3. The argument appeals to I–II.73.1. Hoarding and squandering supply a worked instance of the independence of the chosen objects. A further inference from acquisition to remission remains at issue. -/
theorem incompatible_temporal_objects_show_how_one_vice_can_be_present_without_exercising_its_opposite
    {A : Type}
    (a : A)
    (pursues hoards squanders : A → Prop)
    (avarice : pursues a ∧ hoards a)
    (contrary : ∀ x, hoards x → ¬ squanders x) :
    ¬ (∀ x, pursues x → squanders x) ∧ ¬ squanders a := ⟨Aquinas.MoralSinGravity.two_vices_can_tend_to_incompatible_objects pursues hoards squanders a avarice contrary,contrary _ avarice.2⟩

/-- III.86.3, ad 3. Chosen objects distinguish faults on the side of turning toward created goods. The distinction leaves intact the common aversion from the unchangeable good, the aspect under which each grave fault is an offense. -/
theorem distinct_created_objects_can_share_the_same_aversion_which_must_be_removed_in_reconciliation
    {F G : Type}
    (first second : F)
    (objectOf : F → G)
    (mortal averted offensive : F → Prop)
    (distinctGoods : objectOf first ≠ objectOf second)
    (grave : mortal first ∧ mortal second)
    (common : ∀ f, mortal f → averted f)
    (offense : ∀ f, averted f → offensive f) :
    first ≠ second ∧ (offensive first ∧ offensive second) := ⟨fun eq => distinctGoods (congrArg objectOf eq),offense _ (common _ grave.1),offense _ (common _ grave.2)⟩

/-- III.86.3, arg. 4. The Lord’s Prayer uses the language of debts. To transfer separate cancellations to guilt the argument needs the analogy to preserve both cancellation and retention. -/
theorem separately_forgivable_money_debts_would_be_a_counterexample_under_a_transfer_of_all_debt_relations
    {D : Type}
    (one other : D)
    (cancelled pardoned : D → Prop)
    (money : cancelled one ∧ ¬ cancelled other)
    (transfer : ∀ d, pardoned d ↔ cancelled d) :
    (pardoned one ∧ ¬ pardoned other) ∧ one ≠ other := ⟨⟨(transfer _).2 money.1,fun h => money.2 ((transfer _).1 h)⟩,fun eq => money.2 (eq ▸ money.1)⟩

/-- III.86.3, ad 4. The reply isolates the relation to friendship. Monetary debts can remain while friendship persists. In the threatened analogy the unpaid grave offense would have to remain under that same friendship. -/
theorem an_unpaid_monetary_debt_can_coexist_with_the_friendship_which_a_deliberately_retained_offense_opposes
    {D : Type}
    (coin fault : D)
    (outstanding : D → Prop)
    (friends : Prop)
    (externalDebt : outstanding coin)
    (reconciliation : friends)
    (offense : outstanding fault → ¬ friends) :
    (friends ∧ outstanding coin ∧ ¬ outstanding fault) ∧ coin ≠ fault := by
  have clear : ¬ outstanding fault := fun h => offense h reconciliation
  exact ⟨⟨reconciliation,externalDebt,clear⟩,fun eq => clear (eq ▸ externalDebt)⟩

/-- III.86.3, arg. 5. The objection brings Jeremiah 31 together with the distinction between nature and fault. The opposed judgments concern different respects. Transferring this to a partial restoration by grace requires a further premise. -/
theorem the_same_person_can_be_loved_as_a_nature_and_disapproved_for_a_fault_without_a_contradiction_in_respect
    {R : Type}
    (nature fault : R)
    (approved : R → Prop)
    (creation : approved nature)
    (guilt : ¬ approved fault) :
    nature ≠ fault ∧ (∃ r, approved r) ∧ ∃ r, ¬ approved r := ⟨fun eq => guilt (eq ▸ creation),⟨nature,creation⟩,fault,guilt⟩

/-- III.86.3, ad 5. Romans 6 supplies the end of grace. A person impeded by a grave fault still has a created nature loved by God. That instance cannot support receipt of the grace restoring the order toward glory. -/
theorem the_love_preserving_nature_has_a_wider_scope_than_the_grace_ordering_its_recipient_to_eternal_life
    {P : Type}
    (person : P)
    (lovedByNature inGrace orderedToLife graveImpediment : P → Prop)
    (created : lovedByNature person)
    (obstacle : graveImpediment person)
    (purpose : ∀ p, inGrace p → orderedToLife p)
    (blocks : ∀ p, graveImpediment p → ¬ orderedToLife p) :
    (lovedByNature person ∧ ¬ inGrace person) ∧ ¬ (∀ p, lovedByNature p → inGrace p) := by
  have n : ¬ inGrace person := fun h => blocks _ obstacle (purpose _ h)
  exact ⟨⟨created,n⟩,fun all => n (all _ created)⟩

/-- III.86.3, s. c.. The book on true and false penance uses complete healing as a figure for integral repentance. The argument makes its interpretive premise explicit. Lombard IV.15 c.7 transmits the same example. -/
theorem the_joint_healing_of_the_deaf_and_mute_precludes_claiming_the_figured_integral_repentance_while_reserving_an_offense
    {F : Type}
    (reserved : F)
    (renounced : F → Prop)
    (wholeHealing integralPenance : Prop)
    (figure : integralPenance → wholeHealing)
    (total : wholeHealing → ∀ f, renounced f)
    (retention : ¬ renounced reserved) :
    ¬ wholeHealing ∧ ¬ integralPenance := Lombard.complete_deliverance_in_the_healing_examples_supplies_the_figure_for_integral_repentance reserved renounced wholeHealing integralPenance figure total retention

/-- III.86.3, co.. The first demonstration applies I–II.113.2 to any proposed pardon. A second grave fault would exclude the same grace. Aquinas adds independent arguments from the common reason for repentance and the completeness of divine mercy. -/
theorem pardon_for_one_offense_restores_a_gift_incompatible_with_any_remaining_grave_aversion_in_the_same_person
    {P F : Type}
    (person : P)
    (forgiven reconciled restoredGift inGrace : P → Prop)
    (remainsGrave : P → F → Prop)
    (pardon : forgiven person)
    (friendship : ∀ p, forgiven p → reconciled p)
    (repair : ∀ p, reconciled p → restoredGift p)
    (infusion : ∀ p, restoredGift p → inGrace p)
    (exclusion : ∀ p f, remainsGrave p f → ¬ inGrace p) :
    inGrace person ∧ ∀ f, ¬ remainsGrave person f := by
  have g := Aquinas.MoralJustification.remission_of_guilt_requires_the_effect_of_renewed_favor forgiven reconciled restoredGift inGrace person pardon friendship repair infusion
  exact ⟨g,fun f h => exclusion _ _ h g⟩

end Aquinas.UndividedPardonAndPartialAmendment
