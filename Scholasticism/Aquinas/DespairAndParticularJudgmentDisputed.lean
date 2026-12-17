import Scholasticism.Aquinas.ReverenceAndPovertyOfSpiritDisputed
import Scholasticism.Aquinas.HopeDespair

namespace Aquinas.DespairAndParticularJudgmentDisputed

/-- II-II.20.1, arg. 1. The objection invokes a turning from immutable good and toward mutable good and observes no immediate pursuit of a mutable good in despair. -/
theorem augustines_formula_excludes_despair_only_if_every_turning_to_a_changeable_good_must_be_an_immediate_aim
    {A : Type}
    (immediatelySeeksMutableGood mortalFault : A → Prop)
    (despair : A)
    (description : ¬ immediatelySeeksMutableGood despair)
    (immediateReading : ∀ a, mortalFault a → immediatelySeeksMutableGood a) :
    ¬ mortalFault despair := fun h => description (immediateReading despair h)

/-- II-II.20.1, arg. 2. Matthew 7 supplies the tree image. The objection treats fear of God and horror at one’s own fault as producing despair in the manner of a virtue’s proper act. -/
theorem treating_an_occasion_as_a_good_roots_proper_effect_would_exclude_a_wrong_result
    {A : Type}
    (occasionedByGood directlyFromVirtue wrong : A → Prop)
    (despair : A)
    (occasion : occasionedByGood despair)
    (proposedEquivalence : ∀ a, occasionedByGood a → directlyFromVirtue a)
    (treeReading : ∀ a, directlyFromVirtue a → ¬ wrong a) :
    ¬ wrong despair := fun h => treeReading despair (proposedEquivalence despair occasion) h

/-- II-II.20.1, arg. 3. The objection transfers the absence of further guilt from someone for whom return is impossible to a person still on the way. -/
theorem an_argument_from_the_damned_to_a_pilgrim_requires_invariance_of_imputability_across_states
    {S : Type}
    (failureImputable : S → Prop)
    (finalState way : S)
    (finalCondition : ¬ failureImputable finalState)
    (invariance : failureImputable way → failureImputable finalState) :
    ¬ failureImputable way := fun h => finalCondition (invariance h)

/-- II-II.20.1, s. c.. Aquinas reads Ephesians 4 as a sequence in which loss of hope precedes surrender to further wrongdoing. -/
theorem the_ephesians_passage_presents_despair_as_a_step_toward_other_faults
    {P A : Type}
    (despairs : P → Prop)
    (leadsToWrong : P → A → Prop)
    (person : P)
    (subsequentAct : A)
    (ephesians : despairs person)
    (sequence : leadsToWrong person subsequentAct) :
    ∃ p, despairs p ∧ (∃ a, leadsToWrong p a) := ⟨person, ephesians, subsequentAct, sequence⟩

/-- II-II.20.1, ad 1. The reply distinguishes the order of intention in faults opposed to theological virtues from the order in a pursuit of some particular created good. -/
theorem an_aversion_can_be_primary_while_a_turning_to_a_mutable_good_follows_from_it
    {A : Type}
    (turnsFromImmutable turnsToMutable primarilySeeksMutable : A → Prop)
    (despair : A)
    (aversion : turnsFromImmutable despair)
    (consequence : ∀ a, turnsFromImmutable a → turnsToMutable a)
    (intention : ¬ primarilySeeksMutable despair) :
    ∃ a, turnsToMutable a ∧ ¬ primarilySeeksMutable a := ⟨despair, consequence despair aversion, intention⟩

/-- II-II.20.1, ad 2. Aquinas uses Augustine’s example of pride taking occasion from good works to answer the objection from the good tree. -/
theorem pride_taken_in_a_good_deed_can_be_occasioned_by_it_without_being_its_virtuous_effect
    {A : Type}
    (occasionedByGood properActOfVirtue wrong : A → Prop)
    (pride : A)
    (occasion : occasionedByGood pride)
    (fault : wrong pride)
    (virtue : ∀ a, properActOfVirtue a → ¬ wrong a) :
    ¬ (∀ a, occasionedByGood a → properActOfVirtue a) := fun h => virtue pride (h pride occasion) fault

/-- II-II.20.1, ad 3. The reply compares the limit imposed by a final state with the unexceptional absence of hope for something a person has no prospect of attaining. -/
theorem the_absence_of_hope_for_an_unattainable_good_falls_outside_the_imputability_argued_here
    {G : Type}
    (attainable culpablyAbandoned : G → Prop)
    (outcome : G)
    (outOfReach : ¬ attainable outcome)
    (requiredPossibility : ∀ g, culpablyAbandoned g → attainable g) :
    ¬ culpablyAbandoned outcome := fun h => outOfReach (requiredPossibility outcome h)

/-- II-II.20.2, arg. 1. The objection treats faith as the cause of the certainty of hope and invokes the persistence of an effect while its cause remains. -/
theorem the_inference_from_preserved_faith_assumes_that_the_prior_cause_is_sufficient_by_itself
    {P : Type}
    (faith hope despair : P → Prop)
    (sufficientCause : ∀ p, faith p → hope p)
    (contrary : ∀ p, despair p → ¬ hope p) :
    ∀ p, despair p → ¬ faith p := fun p h f => contrary p h (sufficientCause p f)

/-- II-II.20.2, arg. 2. Cain’s statement about his guilt in Genesis 4 is interpreted as a universal denial of the magnitude of divine pardon. -/
theorem the_genesis_objection_needs_to_read_a_personal_judgment_as_denial_of_infinite_mercy
    {P : Type}
    (despair judgesOwnFaultTooGreat deniesInfiniteMercy : P → Prop)
    (cainReading : ∀ p, despair p → judgesOwnFaultTooGreat p)
    (generalization : ∀ p, judgesOwnFaultTooGreat p → deniesInfiniteMercy p) :
    ∀ p, despair p → deniesInfiniteMercy p := fun p h => generalization p (cainReading p h)

/-- II-II.20.2, arg. 3. The objector compares the particular failure with the Novatian denial of remission for sins after baptism. -/
theorem the_novatian_objection_depends_on_attributing_a_general_denial_to_every_person_who_despairs
    {P : Type}
    (despairs deniesPostbaptismalRemission rejectsArticle : P → Prop)
    (assimilation : ∀ p, despairs p → deniesPostbaptismalRemission p)
    (doctrinalConflict : ∀ p, deniesPostbaptismalRemission p → rejectsArticle p) :
    ∀ p, despairs p → rejectsArticle p := fun p h => doctrinalConflict p (assimilation p h)

/-- II-II.20.2, s. c.. The sed contra distinguishes the dependency of the later act upon the earlier one from the converse dependency. A case with the earlier alone refutes the converse. -/
theorem the_priority_of_faith_is_consistent_with_a_case_of_faith_remaining_after_hope_fails
    {P : Type}
    (faith hope : P → Prop)
    (person : P)
    (abiding : faith person)
    (loss : ¬ hope person) :
    ¬ (∀ p, faith p → hope p) := fun h => loss (h person abiding)

/-- II-II.20.2, ad 1. Aquinas names the believer’s universal judgment a first cause and the assessment of this particular situation a second cause. -/
theorem the_failure_of_a_second_condition_can_prevent_hope_while_its_first_condition_persists
    {P : Type}
    (universalAssent favorableParticularJudgment hopes : P → Prop)
    (person : P)
    (faith : universalAssent person)
    (particularDefect : ¬ favorableParticularJudgment person)
    (secondaryCondition : ∀ p, hopes p → favorableParticularJudgment p) :
    universalAssent person ∧ ¬ hopes person := ⟨faith, fun h => particularDefect (secondaryCondition person h)⟩

/-- II-II.20.2, ad 2. The reply distinguishes the personal failure of hope from the universal negation of divine mercy. -/
theorem an_erroneous_personal_estimate_does_not_entail_denial_of_a_universal_profession_of_mercy
    {P : Type}
    (professesMercy hopesForOwnRemission : P → Prop)
    (person : P)
    (profession : professesMercy person)
    (particularFailure : ¬ hopesForOwnRemission person) :
    ¬ (∀ p, professesMercy p → hopesForOwnRemission p) := Aquinas.HopeDespair.a_universal_profession_can_survive_a_mistaken_personal_estimate professesMercy hopesForOwnRemission person profession particularFailure

/-- II-II.20.2, ad 3. The short reply contrasts denial of remission throughout the Church with a person’s estimate of an individual case. Acceptance of another case suffices to separate them. -/
theorem the_novatian_universal_negation_is_refuted_by_one_accepted_case_of_remission
    {P : Type}
    (postbaptismalSin acceptsPossibleRemission : P → Prop)
    (other : P)
    (afterBaptism : postbaptismalSin other)
    (acceptedCase : acceptsPossibleRemission other) :
    ¬ (∀ p, postbaptismalSin p → ¬ acceptsPossibleRemission p) := fun h => h other afterBaptism acceptedCase

/-- II-II.20.3, arg. 1. The objection invokes unbelief’s destruction of the spiritual foundation together with the preceding possibility of despair apart from unbelief. -/
theorem the_foundational_ranking_of_unbelief_excludes_despair_from_that_first_place_if_the_ranking_is_strict
    {F : Type}
    (rankedAbove : F → F → Prop)
    (greatest : F → Prop)
    (unbelief despair : F)
    (foundation : rankedAbove unbelief despair)
    (maximum : ∀ x, greatest x → ∀ y, ¬ rankedAbove y x) :
    ¬ greatest despair := fun h => maximum despair h unbelief foundation

/-- II-II.20.3, arg. 2. First Corinthians 13 supplies the rank of the goods. The objection applies the rule that a greater evil is opposed to a greater good. -/
theorem pauls_order_of_charity_above_hope_yields_a_ranking_of_opposed_faults_under_the_objectors_rule
    {G F : Type}
    (higherGood : G → G → Prop)
    (graver : F → F → Prop)
    (contrary : G → F)
    (charity hope : G)
    (hatred despair : F)
    (paul : higherGood charity hope)
    (firstContrary : contrary charity = hatred)
    (secondContrary : contrary hope = despair)
    (rankTransfer : ∀ g h, higherGood g h → graver (contrary g) (contrary h)) :
    graver hatred despair := firstContrary ▸ secondContrary ▸ rankTransfer charity hope paul

/-- II-II.20.3, arg. 3. The objection counts an inordinate turning as well as an aversion in other faults and takes despair to involve aversion alone. -/
theorem counting_two_disorders_in_one_fault_ranks_it_above_despair_only_if_gravity_tracks_that_count
    {F : Type}
    (extraDisorderedTurning : F → Prop)
    (graver : F → F → Prop)
    (other despair : F)
    (added : extraDisorderedTurning other)
    (absence : ¬ extraDisorderedTurning despair)
    (counts : ∀ x y, extraDisorderedTurning x → ¬ extraDisorderedTurning y → graver x y) :
    graver other despair := counts other despair added absence

/-- II-II.20.3, s. c.. The article cites Jeremiah 30 and 15 as connecting an incurable wound and resistance to healing with the gravity of despair. -/
theorem the_two_jeremiah_passages_together_support_an_order_of_gravity_by_difficulty_of_healing
    {F : Type}
    (resistsHealing difficultToCure graveByHealing : F → Prop)
    (despair : F)
    (jeremiahFifteen : resistsHealing despair)
    (woundReading : ∀ f, resistsHealing f → difficultToCure f)
    (jeremiahThirty : ∀ f, difficultToCure f → graveByHealing f) :
    graveByHealing despair := jeremiahThirty despair (woundReading despair jeremiahFifteen)

/-- II-II.20.3, ad arg.. Aquinas directs the objections to the distinction between the gravity of a fault in itself and removal of the hoped-for end sustaining a person’s activity. -/
theorem the_collective_reply_identifies_a_special_danger_to_the_agent_in_losing_a_motive_to_persevere
    {P : Type}
    (continues reliesOnHope despairs : P → Prop)
    (worker : P)
    (loss : despairs worker)
    (motive : ∀ p, despairs p → ¬ reliesOnHope p)
    (depending : continues worker → reliesOnHope worker) :
    ¬ continues worker := Aquinas.HopeDespair.despair_can_remove_a_motive_to_persist_in_good_work continues reliesOnHope despairs worker loss motive depending

/-- II-II.20.4, arg. 1. The objection reasons from an alternative cause named in Gregory to the exclusion of acedia. -/
theorem gregorys_attribution_to_lust_excludes_acedia_only_under_a_uniqueness_assumption_about_causes
    {C E : Type}
    (causes : C → E → Prop)
    (lust acedia : C)
    (despair : E)
    (gregory : causes lust despair)
    (distinctCauses : lust ≠ acedia)
    (uniqueness : ∀ x y e, causes x e → causes y e → x = y) :
    ¬ causes acedia despair := fun h => distinctCauses (uniqueness lust acedia despair gregory h)

/-- II-II.20.4, arg. 2. Romans 12 is read as deriving spiritual joy from hope. The objection extends the order to opposites and excludes the reverse order. -/
theorem reversing_a_causal_direction_excludes_the_other_direction_only_if_feedback_is_impossible
    {A : Type}
    (helpsCause : A → A → Prop)
    (joy hope acedia despair : A)
    (romans : helpsCause hope joy)
    (opposites : helpsCause hope joy → helpsCause despair acedia)
    (exclusion : ∀ x y, helpsCause x y → ¬ helpsCause y x) :
    ¬ helpsCause acedia despair := exclusion despair acedia (opposites romans)

/-- II-II.20.4, arg. 3. Augustine takes the Incarnation as an especially clear sign of divine love that awakens hope. The objection sets neglect of such benefits in competition with spiritual dejection. -/
theorem the_inference_from_the_incarnation_to_a_competing_cause_requires_exclusive_causal_attribution
    {C E : Type}
    (explains : C → E → Prop)
    (neglect acedia : C)
    (despair : E)
    (omittedConsideration : explains neglect despair)
    (distinction : neglect ≠ acedia)
    (exclusive : ∀ x y e, explains x e → explains y e → x = y) :
    ¬ explains acedia despair := fun h => distinction (exclusive neglect acedia despair omittedConsideration h)

/-- II-II.20.4, s. c.. The text identifies the relevant entry in the Moralia’s catalogue of vices. The claim concerns the genealogy Gregory assigns. -/
theorem gregory_includes_despair_among_the_effects_assigned_to_acedia
    {F : Type}
    (listedAmongEffectsOfAcedia assignedToAcedia : F → Prop)
    (despair : F)
    (moralia : listedAmongEffectsOfAcedia despair)
    (catalogue : ∀ f, listedAmongEffectsOfAcedia f → assignedToAcedia f) :
    assignedToAcedia despair := catalogue despair moralia

/-- II-II.20.4, ad 1. The reply points to the preceding division. Attraction to bodily pleasure can make a spiritual good seem undesirable, while spiritual dejection can make it seem unattainable. -/
theorem lust_and_dejection_can_block_two_different_features_needed_for_hope
    {G : Type}
    (desirable attainable hoped : G → Prop)
    (seenUnderDistraction seenUnderDejection : G)
    (distracted : ¬ desirable seenUnderDistraction)
    (downcast : ¬ attainable seenUnderDejection)
    (conditions : ∀ g, hoped g → desirable g ∧ attainable g) :
    ¬ hoped seenUnderDistraction ∧ ¬ hoped seenUnderDejection := ⟨fun h => distracted (conditions seenUnderDistraction h).1, fun h => downcast (conditions seenUnderDejection h).2⟩

/-- II-II.20.4, ad 2. Aquinas appeals to Aristotle on the reciprocal relations between hope and pleasure and distinguishes the more direct tendency to good from the obstacle of sadness. -/
theorem a_causal_influence_from_hope_to_joy_can_coexist_with_an_influence_of_joy_on_hope
    {A : Type}
    (encourages : A → A → Prop)
    (hope joy : A)
    (positiveEffect : encourages hope joy)
    (reciprocalEffect : encourages joy hope) :
    ¬ (∀ x y, encourages x y → ¬ encourages y x) := fun h => h hope joy positiveEffect reciprocalEffect

/-- II-II.20.4, ad 3. Aquinas treats the neglect named in the objection as a possible effect of sadness, which turns attention toward what saddens the person. -/
theorem neglect_of_benefits_can_intervene_between_dejection_and_a_loss_of_hope
    {P : Type}
    (dejected dwellsOnSorrow neglectsBenefits : P → Prop)
    (person : P)
    (state : dejected person)
    (attention : ∀ p, dejected p → dwellsOnSorrow p)
    (neglect : ∀ p, dwellsOnSorrow p → neglectsBenefits p) :
    neglectsBenefits person := neglect person (attention person state)

end Aquinas.DespairAndParticularJudgmentDisputed
