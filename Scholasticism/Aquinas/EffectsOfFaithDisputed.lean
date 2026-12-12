import Scholasticism.Aquinas.CausesOfFaithDisputed
import Scholasticism.Aquinas.FaithEffects

namespace Aquinas.EffectsOfFaithDisputed

/-- II-II.7.1, arg. 1. The objection takes the fear prior to believing in Sirach 2 as the very fear whose origin is disputed. -/
theorem if_the_same_fear_precedes_faith_it_cannot_also_depend_on_faith_in_the_same_strict_order
    {A : Type}
    (earlier causes : A → A → Prop)
    (fear faith : A)
    (sirach : earlier fear faith)
    (temporalEffect : ∀ a b, causes a b → earlier a b)
    (asymmetry : ∀ a b, earlier a b → ¬ earlier b a) :
    ¬ causes faith fear := fun h => asymmetry fear faith sirach (temporalEffect faith fear h)

/-- II-II.7.1, arg. 2. The objection joins the contrary tendencies of hope and fear to the gloss’s attribution of hope to faith. -/
theorem excluding_a_common_cause_for_all_contrary_effects_would_separate_faith_from_fear
    {A : Type}
    (contrary causes : A → A → Prop)
    (faith hope fear : A)
    (opposition : contrary hope fear)
    (gloss : causes faith hope)
    (exclusion : ∀ a b c, contrary b c → causes a b → ¬ causes a c) :
    ¬ causes faith fear := exclusion faith hope fear opposition gloss

/-- II-II.7.1, arg. 3. The objection contrasts first truth as good and the evil feared, then transfers the contrast from objects to the causal relation between acts. -/
theorem preventing_one_formal_object_from_having_effects_about_a_contrary_object_would_exclude_fear
    {A O : Type}
    (objectOf : A → O)
    (contrary : O → O → Prop)
    (causes : A → A → Prop)
    (faith fear : A)
    (objects : contrary (objectOf faith) (objectOf fear))
    (proposedRestriction : ∀ a b, contrary (objectOf a) (objectOf b) → ¬ causes a b) :
    ¬ causes faith fear := proposedRestriction faith fear objects

/-- II-II.7.1, s. c.. Aquinas again cites James 2. A single witness suffices against a universal incompatibility between faith and fear. -/
theorem james_links_belief_with_trembling_without_assuming_a_good_disposition
    {P : Type}
    (affirms trembles : P → Prop)
    (witness : P)
    (james : affirms witness ∧ trembles witness) :
    ¬ (∀ p, affirms p → ¬ trembles p) := fun h => h witness james.1 james.2

/-- II-II.7.1, ad 1. Aquinas orders the initial belief in divine excellence, reverential fear and submission to further revealed promises. -/
theorem an_initial_belief_can_lead_to_reverence_and_reverence_to_a_further_assent
    {A : Type}
    (disposesTo : A → A → Prop)
    (initialBelief reverence furtherBelief : A)
    (recognition : disposesTo initialBelief reverence)
    (commitment : disposesTo reverence furtherBelief)
    (stages : initialBelief ≠ furtherBelief) :
    ∃ a b c, a ≠ c ∧ disposesTo a b ∧ disposesTo b c := ⟨initialBelief, reverence, furtherBelief, stages, recognition, commitment⟩

/-- II-II.7.1, ad 2. The reply distinguishes believing a promise of reward and believing a threat of punishment, so the opposing responses attach to different contents. -/
theorem one_faith_can_generate_hope_and_fear_through_distinct_objects_of_judgment
    {C : Type}
    (believed groundsHope groundsFear : C → Prop)
    (reward punishment : C)
    (promise : believed reward ∧ groundsHope reward)
    (threat : believed punishment ∧ groundsFear punishment)
    (distinctContents : reward ≠ punishment) :
    ∃ x y, x ≠ y ∧ believed x ∧ groundsHope x ∧ believed y ∧ groundsFear y := ⟨reward, punishment, distinctContents, promise.1, promise.2, threat⟩

/-- II-II.7.1, ad 3. Aquinas distinguishes first truth as formal object from materially believed truths about separation from God or punishment. -/
theorem the_good_formal_ground_of_faith_can_authorize_a_claim_about_a_feared_evil
    {C G : Type}
    (ground : C → G)
    (concernsEvil canPromptFear : C → Prop)
    (firstTruth : G)
    (judgmentOnPunishment : C)
    (authority : ground judgmentOnPunishment = firstTruth)
    (material : concernsEvil judgmentOnPunishment)
    (fearObject : ∀ c, concernsEvil c → canPromptFear c) :
    ∃ c, ground c = firstTruth ∧ canPromptFear c := ⟨judgmentOnPunishment, authority, fearObject judgmentOnPunishment material⟩

/-- II-II.7.2, arg. 1. The objection assigns faith to intellect and purity of heart to affection, presupposing that the two faculties so considered cannot affect one another. -/
theorem subject_confined_causation_would_exclude_direct_intellectual_effects_on_affection
    {A F : Type}
    (subjectOf : A → F)
    (causes : A → A → Prop)
    (faith purification : A)
    (distinctFaculties : subjectOf faith ≠ subjectOf purification)
    (sameSubject : ∀ a b, causes a b → subjectOf a = subjectOf b) :
    ¬ causes faith purification := fun h => distinctFaculties (sameSubject faith purification h)

/-- II-II.7.2, arg. 2. Aquinas’s objector points to the coexistence of an unformed habit and sinful impurity. -/
theorem unformed_faith_supplies_an_objection_to_the_claim_of_automatic_complete_purity
    {P : Type}
    (hasFaith impure : P → Prop)
    (person : P)
    (unformed : hasFaith person)
    (fault : impure person) :
    ¬ (∀ p, hasFaith p → ¬ impure p) := fun h => h person unformed fault

/-- II-II.7.2, arg. 3. The objection gives obscurity as evidence that faith has failed to purify even its own subject. -/
theorem equating_every_intellectual_purification_with_removal_of_obscurity_would_exclude_faiths_purifying_role
    {A : Type}
    (obscure purifiesIntellect : A → Prop)
    (faith : A)
    (mirror : obscure faith)
    (proposedRequirement : ∀ a, purifiesIntellect a → ¬ obscure a) :
    ¬ purifiesIntellect faith := fun h => proposedRequirement faith h mirror

/-- II-II.7.2, s. c.. In Acts 15 Peter attributes purification through faith to the people in question, supplying the existential instance asserted by the counterauthority. -/
theorem peters_witness_at_the_council_names_faith_in_the_purification_of_hearts
    {P : Type}
    (throughFaith purified : P → Prop)
    (hearer : P)
    (petrineWitness : throughFaith hearer ∧ purified hearer) :
    ∃ p, throughFaith p ∧ purified p := ⟨hearer, petrineWitness⟩

/-- II-II.7.2, ad 1. The reply distinguishes a good as known in the intellect from its capacity to move appetite. -/
theorem apprehending_a_good_can_move_the_affections_across_a_distinction_of_powers
    {O : Type}
    (understoodAsGood aptToMoveAffection : O → Prop)
    (good : O)
    (apprehension : understoodAsGood good)
    (appetiteRule : ∀ x, understoodAsGood x → aptToMoveAffection x) :
    ∃ x, understoodAsGood x ∧ aptToMoveAffection x := ⟨good, apprehension, appetiteRule good apprehension⟩

/-- II-II.7.2, ad 2. Aquinas assigns to unformed faith the exclusion of a contrary intellectual error while the complete purification under discussion also involves charity. -/
theorem removal_of_one_opposed_error_need_not_remove_every_kind_of_impurity
    {P : Type}
    (hasUnformedFaith opposedErrorCleared completelyPurified : P → Prop)
    (believer : P)
    (habit : hasUnformedFaith believer)
    (errorRule : ∀ p, hasUnformedFaith p → opposedErrorCleared p)
    (otherFault : ¬ completelyPurified believer) :
    ∃ p, opposedErrorCleared p ∧ ¬ completelyPurified p := ⟨believer, errorRule believer habit, otherFault⟩

/-- II-II.7.2, ad 3. The reply contrasts the finite intellect’s condition in this life with the impurity of fault. -/
theorem an_obscurity_due_to_the_natural_limits_of_a_knower_need_not_be_moral_impurity
    {P : Type}
    (naturalObscurity moralImpurity : P → Prop)
    (wayfarer : P)
    (finiteGrasp : naturalObscurity wayfarer)
    (blameless : ¬ moralImpurity wayfarer) :
    ¬ (∀ p, naturalObscurity p → moralImpurity p) := fun h => blameless (h wayfarer finiteGrasp)

end Aquinas.EffectsOfFaithDisputed
