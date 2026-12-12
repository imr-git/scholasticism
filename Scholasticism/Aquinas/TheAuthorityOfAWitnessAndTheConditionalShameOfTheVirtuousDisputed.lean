import Scholasticism.Aquinas.UndeservedReproachTheWitnessOfActsAndPublicOpinionDisputed

namespace Aquinas.TheAuthorityOfAWitnessAndTheConditionalShameOfTheVirtuousDisputed

/-- II-II.144.3, arg. 1. The objection cites the desire to be admired by someone of good character. If a less familiar person’s judgment carries more weight than a familiar person’s, the existing account predicts greater shame before the former. -/
theorem a_distant_witness_whose_judgment_is_especially_respected_can_weigh_more_than_a_nearer_observer
    {P : Type}
    (moreWeight moreShame : P → P → Prop)
    (respected familiar : P)
    (authority : moreWeight respected familiar)
    (judgment : ∀ x y, moreWeight x y → moreShame x y) :
    moreShame respected familiar := Aquinas.ShameAndReproach.the_weight_given_to_a_witness_matters_to_shame moreWeight moreShame respected familiar authority judgment

/-- II-II.144.3, arg. 2. The objection considers those joined by similar practices, one of whom is unlikely to prohibit what both do. This form of connection need not give an agent reason to anticipate reproach. -/
theorem a_person_connected_by_a_shared_wrong_can_lack_the_disapproval_that_would_give_rise_to_fear_of_reproach
    {P : Type}
    (linkedBySimilarPractice expectedToCondemn : P → Prop)
    (companion : P)
    (similarity : linkedBySimilarPractice companion)
    (reaction : ¬ expectedToCondemn companion) :
    ¬ (∀ p, linkedBySimilarPractice p → expectedToCondemn p) := fun h => reaction (h companion similarity)

/-- II-II.144.3, arg. 3. The objection considers the damage of a report reaching many and assumes that those close to someone usually refrain from passing it on. If exposure increases the anticipated effect, the less familiar witness may matter more. -/
theorem a_wider_audience_can_increase_the_effect_of_a_strangers_testimony_even_when_friendship_would_limit_its_circulation
    {P : Type}
    (largerAudience largerExpectedEffect : P → P → Prop)
    (distant close : P)
    (publicity : largerAudience distant close)
    (effect : ∀ x y, largerAudience x y → largerExpectedEffect x y) :
    largerExpectedEffect distant close := effect distant close publicity

/-- II-II.144.3, arg. 4. The objection cites three cases from Aristotle, a newly approached friend, a first request and an observer who has never seen one fail. A valued outcome depending upon a new acquaintance can give a reason for apprehension outside familiar circles. -/
theorem the_risk_of_losing_a_first_favorable_judgment_can_make_a_new_acquaintance_a_significant_witness
    {P : Type}
    (familiar valuedOutcomeAtStake reasonForConcern : P → Prop)
    (newAcquaintance : P)
    (newPerson : ¬ familiar newAcquaintance)
    (stake : valuedOutcomeAtStake newAcquaintance)
    (effect : ∀ p, valuedOutcomeAtStake p → reasonForConcern p) :
    ∃ p, ¬ familiar p ∧ reasonForConcern p := ⟨newAcquaintance,newPerson,effect newAcquaintance stake⟩

/-- II-II.144.3, s. c.. The contrary cites the greater shame felt before persons who will remain present. The body explains it by the lasting effects a judgment may have in a continuing relationship. -/
theorem ongoing_association_can_give_a_judgment_a_longer_lasting_effect_than_that_of_a_passing_stranger
    {P : Type}
    (longerAssociation longerEffect greaterWeight : P → P → Prop)
    (familiar stranger : P)
    (continued : longerAssociation familiar stranger)
    (persistence : ∀ x y, longerAssociation x y → longerEffect x y)
    (significance : ∀ x y, longerEffect x y → greaterWeight x y) :
    greaterWeight familiar stranger := significance familiar stranger (persistence familiar stranger continued)

/-- II-II.144.3, ad 1. The reply grants the authority of a wise person who is distant and that of an intimate who knows the facts. The routes to a weighty judgment rest on distinct sources of knowledge. -/
theorem sound_general_judgment_and_intimate_knowledge_of_particular_deeds_supply_different_grounds_for_weighting_a_witness
    {P : Type}
    (generalRectitude particularKnowledge authoritative : P → Prop)
    (sage familiar : P)
    (wisdom : generalRectitude sage)
    (proximity : particularKnowledge familiar)
    (sound : ∀ p, generalRectitude p → authoritative p)
    (informed : ∀ p, particularKnowledge p → authoritative p) :
    authoritative sage ∧ authoritative familiar := ⟨sound sage wisdom,informed familiar proximity⟩

/-- II-II.144.3, ad 2. Aquinas says the agent expects no condemning judgment from a companion who does not see the common practice as base. This gives a reason why closeness alone fails to predict the passion. -/
theorem knowledge_of_a_shared_fault_can_remove_the_expectation_of_condemnation_despite_closeness
    {P : Type}
    (familiar seesPracticeAsBase expectsReproachFrom : P → Prop)
    (associate : P)
    (kinship : familiar associate)
    (acquiescence : ¬ seesPracticeAsBase associate)
    (basis : ∀ p, expectsReproachFrom p → seesPracticeAsBase p) :
    ∃ p, familiar p ∧ ¬ expectsReproachFrom p := ⟨associate,kinship,fun h => acquiescence (basis associate h)⟩

/-- II-II.144.3, ad 3. The reply places the case of disclosure under the effect of testimony. Given the greater harm expected from reputational damage before many people, the weight-of-testimony argument explains greater shame. -/
theorem wider_reputational_harm_is_a_consideration_of_effect_in_weighting_a_report
    {P : Type}
    (widerHarm weighted moreShame : P → P → Prop)
    (public privateObserver : P)
    (spread : widerHarm public privateObserver)
    (consequence : ∀ x y, widerHarm x y → weighted x y)
    (significance : ∀ x y, weighted x y → moreShame x y) :
    moreShame public privateObserver := Aquinas.ShameAndReproach.the_weight_given_to_a_witness_matters_to_shame weighted moreShame public privateObserver (consequence public privateObserver spread) significance

/-- II-II.144.3, ad 4. The reply explains the change from a favorable opinion, the contrast with the earlier impression and the threatened request or new friendship. A judgment can have consequences by either destroying a good already possessed or preventing a good sought. -/
theorem the_loss_of_a_prior_good_opinion_and_the_obstruction_of_a_new_friendship_both_belong_to_the_effect_of_testimony
    {P : Type}
    (losesGoodOpinion blocksRequestOrFriendship threatensValuedGood : P → Prop)
    (past future : P)
    (old : losesGoodOpinion past)
    (newOpportunity : blocksRequestOrFriendship future)
    (loss : ∀ p, losesGoodOpinion p → threatensValuedGood p)
    (obstacle : ∀ p, blocksRequestOrFriendship p → threatensValuedGood p) :
    threatensValuedGood past ∧ threatensValuedGood future := ⟨loss past old,obstacle future newOpportunity⟩

/-- II-II.144.4, arg. 1. The objector uses Jeremiah’s address and an assumed opposition of effects. The absence of present shame can occur in a person who would grieve wrongdoing or in a person who sees no wrong. Thus it does not identify a single moral disposition. -/
theorem the_prophetic_portrait_of_a_shameless_person_does_not_identify_every_person_without_present_shame_with_that_portrait
    {P : Type}
    (feels wouldFeel : P → Prop)
    (virtuous shameless : P)
    (stable : ¬ feels virtuous ∧ wouldFeel virtuous)
    (hardened : ¬ feels shameless ∧ ¬ wouldFeel shameless) :
    (∃ p, ¬ feels p ∧ wouldFeel p) ∧ (∃ p, ¬ feels p ∧ ¬ wouldFeel p) := Aquinas.ShameAndReproach.the_absence_of_current_shame_can_have_opposite_explanations feels wouldFeel virtuous shameless stable hardened

/-- II-II.144.4, arg. 2. The objection observes that signs at which people blush can occur in the virtuous. A sign applied in error blocks the inference from its public appearance to the vice it usually suggests. -/
theorem signs_that_others_associate_with_a_fault_can_draw_shame_even_when_the_person_does_not_have_that_fault
    {P : Type}
    (appearsToHaveFault hasFault : P → Prop)
    (virtuous : P)
    (appearance : appearsToHaveFault virtuous)
    (innocence : ¬ hasFault virtuous) :
    ¬ (∀ p, appearsToHaveFault p → hasFault p) := fun h => innocence (h virtuous appearance)

/-- II-II.144.4, arg. 3. The objection points to a virtuous person falsely accused. The previous reading of the psalm supplies a counterexample to the unrestricted passage from being blamed to having a fault, which the reply needs. -/
theorem the_undeserved_public_disgrace_of_a_virtuous_person_does_not_supply_a_deserving_fault
    {A : Type}
    (blamed faithful culpable : A → Prop)
    (act : A)
    (falseBlame : faithful act ∧ blamed act)
    (innocence : ∀ a, faithful a → ¬ culpable a) :
    ¬ (∀ a, blamed a → culpable a) := Aquinas.UndeservedReproachTheWitnessOfActsAndPublicOpinionDisputed.the_psalmists_undeserved_reproach_refutes_an_inference_from_public_disgrace_to_a_voluntary_fault blamed faithful culpable act falseBlame innocence

/-- II-II.144.4, arg. 4. The objection invokes the prior classification of shame among the parts of temperance. The inference to a present feeling depends on interpreting that relation as current exercise in every temperate person. -/
theorem the_inference_from_temperance_to_present_shame_requires_every_preparatory_part_to_be_currently_exercised
    {P : Type}
    (temperate exercisesAllConditions feelsShame : P → Prop)
    (person : P)
    (whole : temperate person)
    (necessity : ∀ p, temperate p → exercisesAllConditions p)
    (classification : ∀ p, exercisesAllConditions p → feelsShame p) :
    feelsShame person := classification person (necessity person whole)

/-- II-II.144.4, s. c.. The contrary uses Ethics 4. The body reads it as excluding present difficulty in avoiding the shameful act in the virtuous, while retaining an actual disposition to reject wrongdoing if that occasion were presented. -/
theorem aristotles_exclusion_of_present_shame_in_the_fully_well_disposed_allows_a_real_conditional_aversion_to_wrongdoing
    {P : Type}
    (actuallyFears wouldBeAshamed : P → Prop)
    (virtuous : P)
    (perfection : ¬ actuallyFears virtuous)
    (disposition : wouldBeAshamed virtuous) :
    ¬ (∀ p, wouldBeAshamed p → actuallyFears p) := fun h => perfection (h virtuous disposition)

theorem fear_of_disgrace_can_require_both_recognition_of_the_evil_and_its_apprehended_difficulty : ∃ (shame : Bool → Bool → Bool), shame true false = false ∧ shame false true = false ∧ shame true true = true :=
  ⟨Bool.and,rfl,rfl,rfl⟩

/-- II-II.144.4, ad 2. The reply cites 1 Thessalonians 5 and Ethics 4 for avoiding what supplies an outward appearance of evil. Extending care over such appearances leaves room to distinguish a misleading appearance from an actual vice. -/
theorem the_admonition_in_first_thessalonians_concerns_care_for_the_appearance_of_acts_as_well_as_true_faults
    {A : Type}
    (appearsFaulty trulyFaulty toBeAvoided : A → Prop)
    (apparent : A)
    (publicSign : appearsFaulty apparent)
    (blameless : ¬ trulyFaulty apparent)
    (care : ∀ a, appearsFaulty a → toBeAvoided a) :
    ∃ a, toBeAvoided a ∧ ¬ trulyFaulty a := ⟨apparent,care apparent publicSign,blameless⟩

/-- II-II.144.4, ad 3. The reply distinguishes the first movement of passion from the reasoned judgment a virtuous person makes about the accusation. Two stages can carry different attitudes toward the same reproach. -/
theorem an_initial_movement_of_shame_can_precede_the_judgment_that_a_reproach_is_undeserved
    {S : Type}
    (feelsMovement endorsesCharge : S → Prop)
    (first considered : S)
    (impulse : feelsMovement first)
    (judgment : ¬ endorsesCharge considered)
    (succession : first ≠ considered) :
    ∃ x y, x ≠ y ∧ feelsMovement x ∧ ¬ endorsesCharge y := ⟨first,considered,succession,impulse,judgment⟩

theorem shame_can_have_a_preparatory_place_in_temperance_without_being_a_species_in_its_proper_matter : Aquinas.PartsOfTemperance.relation .shame = .integral ∧ Aquinas.PartsOfTemperance.relation .shame ≠ .species := by decide

end Aquinas.TheAuthorityOfAWitnessAndTheConditionalShameOfTheVirtuousDisputed
