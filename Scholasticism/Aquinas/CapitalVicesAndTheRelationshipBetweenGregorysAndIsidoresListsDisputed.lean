import Scholasticism.Aquinas.TheGravityOfAvariceAndTheKindOfPleasureSoughtDisputed
import Scholasticism.Aquinas.MoralCapitalVices

namespace Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed

/-- II-II.118.7, arg. 1. The objector argues from the status of liberality and prodigality to the status of avarice. That inference needs a correspondence of rank between the opposing habits. -/
theorem the_objection_from_liberalitys_rank_requires_opposite_virtues_and_vices_to_have_matching_priority
    {V : Type}
    (capital principalOpposite : V → Prop)
    (avarice : V)
    (oppositeRank : ¬ principalOpposite avarice)
    (matchingRank : ∀ v, capital v → principalOpposite v) :
    ¬ capital avarice := fun h => oppositeRank (matchingRank avarice h)

/-- II-II.118.7, arg. 2. The objection appeals to the instrumental status of wealth in Ethics 1. Excluding it from the ends which organize other choices requires the stronger condition of finality without qualification. -/
theorem the_argument_from_wealth_as_a_means_requires_every_principal_motive_to_be_an_ultimate_end
    {G : Type}
    (ultimate guidesOtherChoices : G → Prop)
    (wealth : G)
    (instrument : ¬ ultimate wealth)
    (proposed : ∀ g, guidesOtherChoices g → ultimate g) :
    ¬ guidesOtherChoices wealth := fun h => instrument (proposed wealth h)

/-- II-II.118.7, arg. 3. Gregory cites fear of need and pride as possible origins of avarice. The objection treats being an effect of some motive as incompatible with motivating other acts. -/
theorem gregorys_account_of_avarice_as_an_effect_excludes_it_as_a_cause_only_given_an_exclusive_assumption
    {V : Type}
    (arisesFrom : V → V → Prop)
    (capital : V → Prop)
    (avarice fear : V)
    (origin : arisesFrom avarice fear)
    (exclusive : ∀ v w, arisesFrom v w → ¬ capital v) :
    ¬ capital avarice := exclusive avarice fear origin

/-- II-II.118.7, s. c.. The contrary gives Gregory’s classification as a textual premise. Applying the First Part of the Second Part’s criterion to a secondary act undertaken for that end exhibits the sense of capitality at stake. -/
theorem gregorys_listing_of_avarice_as_capital_can_be_used_with_the_earlier_rule_of_direction_by_an_end
    {V A : Type}
    (forEndOf guidedBy : A → V → Prop)
    (capital : V → Prop)
    (avarice : V)
    (act : A)
    (gregory : capital avarice)
    (motive : forEndOf act avarice)
    (rule : ∀ a v, capital v → forEndOf a v → guidedBy a v) :
    guidedBy act avarice := Aquinas.MoralCapitalVices.a_capital_vice_directs_other_faults_by_the_end forEndOf guidedBy capital avarice act gregory motive rule

/-- II-II.118.7, ad 1. The reply distinguishes goods that stand highest by reason from those which strongly attract the sensible appetite. Money’s importance for the latter can coexist with a lesser rank for liberality among virtues. -/
theorem the_priorities_of_reason_and_of_sensible_desire_need_not_rank_opposing_habits_in_the_same_way
    {V : Type}
    (principalForReason principalForSensibleDesire : V → Prop)
    (wealth : V)
    (sensiblePriority : principalForSensibleDesire wealth)
    (rationalPriorityAbsent : ¬ principalForReason wealth) :
    ¬ (∀ v, principalForSensibleDesire v → principalForReason v) := fun h => rationalPriorityAbsent (h wealth sensiblePriority)

/-- II-II.118.7, ad 2. Aquinas relates the exchangeability of money to its resemblance to the promised sufficiency of happiness. The earlier proof gives one instance where a desired purchasable good directs action toward gaining the means. -/
theorem an_instrument_desired_for_its_many_possible_uses_can_itself_become_an_end_of_an_intermediate_choice
    {G A : Type}
    (purchasable desired : G → Prop)
    (pursuedForWealth : A → Prop)
    (undertakenFor : A → G → Prop)
    (act : A)
    (good : G)
    (choice : undertakenFor act good)
    (want : desired good)
    (priced : purchasable good)
    (instrument : ∀ a g, undertakenFor a g → desired g → purchasable g → pursuedForWealth a) :
    pursuedForWealth act := Aquinas.AvariceAndWealth.the_exchangeability_of_money_makes_it_an_end_for_many_further_choices purchasable desired pursuedForWealth undertakenFor act good choice want priced instrument

/-- II-II.118.7, ad 3. The reply allows a capital vice occasionally to arise from another source even though other faults commonly arise from it. A directed chain shows the compatibility. The proof does not estimate how often either relation occurs. -/
theorem a_vice_can_be_motivated_by_another_and_in_turn_motivate_a_further_fault
    {V : Type}
    (motivates : V → V → Prop)
    (fear avarice secondary : V)
    (origin : motivates fear avarice)
    (subsequent : motivates avarice secondary) :
    ∃ v, (∃ prior, motivates prior v) ∧ (∃ later, motivates v later) := ⟨avarice,⟨fear,origin⟩,⟨secondary,subsequent⟩⟩

/-- II-II.118.8, arg. 1. The objector finds perjury opposed to religion and hardness opposed to mercy, among other examples. To exclude a common capital cause requires that the derived faults share its specific classification. -/
theorem the_objection_from_varied_opposing_virtues_treats_a_daughter_as_if_it_had_to_share_its_parents_species
    {V K : Type}
    (species : V → K)
    (daughterOf : V → V → Prop)
    (avarice perjury : V)
    (different : species perjury ≠ species avarice)
    (assumption : ∀ v w, daughterOf v w → species v = species w) :
    ¬ daughterOf perjury avarice := fun h => different (assumption perjury avarice h)

/-- II-II.118.8, arg. 2. The objection groups betrayal, fraud and false assertion under deception and asks why they are listed distinctly. Identity of entries would need a stronger criterion than overlap under a general term. -/
theorem sharing_a_generic_description_of_deception_would_identify_two_entries_only_if_that_description_were_unique_to_one
    {V : Type}
    (involvesDeception : V → Prop)
    (falseAssertion betrayal : V)
    (former : involvesDeception falseAssertion)
    (latter : involvesDeception betrayal)
    (unique : ∀ v w, involvesDeception v → involvesDeception w → v = w) :
    falseAssertion = betrayal := unique falseAssertion betrayal former latter

/-- II-II.118.8, arg. 3. The objection sets Isidore’s nine names against Gregory’s seven. Inadequacy does follow from an uncovered member, but mere difference of length has yet to establish one. -/
theorem a_longer_list_of_special_terms_challenges_a_shorter_list_only_if_it_has_an_entry_outside_its_headings
    {I G : Type}
    (fallsUnder : I → G → Prop)
    (item : I)
    (allegedlyUncovered : ∀ g, ¬ fallsUnder item g) :
    ¬ (∀ i, ∃ g, fallsUnder i g) := fun h => (h item).elim (fun g hg => allegedlyUncovered g hg)

/-- II-II.118.8, arg. 4. The objection proposes Aristotle’s types of illiberality as additional entries. Their relevance depends on whether the list is meant as a division into species or as an account of faults proceeding from an end. -/
theorem the_objection_from_aristotles_enumeration_requires_identifying_species_of_illiberality_with_further_faults_it_can_motivate
    {V : Type}
    (speciesOfIlliberality daughterOfAvarice : V → Prop)
    (caseType : V)
    (aristotle : speciesOfIlliberality caseType)
    (identification : ∀ v, speciesOfIlliberality v → daughterOfAvarice v) :
    daughterOfAvarice caseType := identification caseType aristotle

/-- II-II.118.8, arg. 5. The objector cites Aristotle’s distinction of tyranny from illiberality. Inferring that a fault can never proceed from acquisitiveness on those grounds requires that every such act have the same classification. -/
theorem the_objection_from_tyranny_requires_every_person_committing_a_derived_fault_to_be_classed_under_illiberality
    {A : Type}
    (unjustGrave classedIlliberal : A → Prop)
    (caseAct : A)
    (tyranny : unjustGrave caseAct)
    (aristotle : ¬ classedIlliberal caseAct) :
    ¬ (∀ a, unjustGrave a → classedIlliberal a) := fun h => aristotle (h caseAct tyranny)

/-- II-II.118.8, s. c.. The contrary cites Gregory’s enumerated daughter vices. Aquinas’s later distinction between excessive retention and acquisition supplies different ways in which a single motive can explain distinct wrongs. -/
theorem gregorys_enumeration_includes_hardness_toward_need_and_restlessness_about_gain_under_a_common_motive
    {A : Type}
    (refusesMercy pursuesImproperGain motivatedByWealth : A → Prop)
    (refusal pursuit : A)
    (retention : refusesMercy refusal)
    (acquisition : pursuesImproperGain pursuit)
    (holds : ∀ a, refusesMercy a → motivatedByWealth a)
    (gains : ∀ a, pursuesImproperGain a → motivatedByWealth a) :
    motivatedByWealth refusal ∧ motivatedByWealth pursuit := Aquinas.AvariceAndWealth.retaining_and_acquiring_wealth_can_generate_different_secondary_vices refusesMercy pursuesImproperGain motivatedByWealth refusal pursuit retention acquisition holds gains

/-- II-II.118.8, ad 1. A capital vice has daughters through the ends for which other acts are chosen. This relation is compatible with a difference of species, which would be impossible under the objector’s identification of daughters with species. -/
theorem a_fault_may_be_directed_toward_another_vices_end_while_remaining_distinct_in_species
    {V K : Type}
    (species : V → K)
    (forEndOf daughterOf : V → V → Prop)
    (fault avarice : V)
    (endSought : forEndOf fault avarice)
    (direction : ∀ v w, forEndOf v w → daughterOf v w)
    (distinctKinds : species fault ≠ species avarice) :
    daughterOf fault avarice ∧ species fault ≠ species avarice := ⟨direction fault avarice endSought,distinctKinds⟩

inductive GregorianFault where
  | betrayal | fraud | falseAssertion | perjury | restlessness | violence | hardness
  deriving DecidableEq

inductive IsidorianFault where
  | lying | fraud | theft | perjury | shamefulGain | falseWitness | violence | inhumanity | rapacity
  deriving DecidableEq

def broaderHeading : IsidorianFault → GregorianFault
  | .lying | .falseWitness => .falseAssertion
  | .fraud | .theft => .fraud
  | .perjury => .perjury
  | .shamefulGain => .restlessness
  | .violence | .rapacity => .violence
  | .inhumanity => .hardness

/-- II-II.118.8, ad 2. The three terms identified by the reply remain different members of Gregory's list. -/
theorem the_three_terms_referred_back_to_the_answer_are_distinct_entries_in_gregorys_classification : GregorianFault.betrayal ≠ .fraud ∧ GregorianFault.fraud ≠ .falseAssertion ∧
    GregorianFault.betrayal ≠ .falseAssertion := by decide

/-- II-II.118.8, ad 3. Two entries share the false-assertion heading and the displayed reduction is not onto. -/
theorem isidores_terms_for_lying_and_false_witness_share_a_heading_and_the_indicated_reduction_need_not_reach_betrayal (i : IsidorianFault) :
    (broaderHeading i = .falseAssertion ↔ i = .lying ∨ i = .falseWitness) ∧
    broaderHeading i ≠ .betrayal := by cases i <;> decide

/-- II-II.118.8, ad 4. A positive but small transfer and a zero transfer are distinct cases. -/
theorem small_gifts_and_no_gifts_can_differentiate_species_of_illiberality_without_asserting_a_causal_order_between_them (small threshold : Nat) (positive : 0 < small) (below : small < threshold) :
    small ≠ 0 ∧ small < threshold := ⟨Nat.ne_of_gt positive,below⟩

/-- II-II.118.8, ad 5. Aquinas distinguishes ordinary illiberality from large acts of injustice ascribed to tyrants. The proof isolates the change of classification under the two descriptions. -/
theorem classification_of_grave_public_injustice_does_not_make_every_such_case_an_instance_of_ordinary_illiberality
    {A : Type}
    (underOrdinaryMeasure illiberal tyrannicalInjustice : A → Prop)
    (act : A)
    (gravity : tyrannicalInjustice act)
    (exceedsOrdinary : ¬ underOrdinaryMeasure act)
    (condition : ∀ a, illiberal a → underOrdinaryMeasure a) :
    tyrannicalInjustice act ∧ ¬ illiberal act := ⟨gravity,fun h => exceedsOrdinary (condition act h)⟩

end Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed
