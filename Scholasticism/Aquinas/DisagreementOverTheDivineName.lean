import Scholasticism.Aquinas.NamesOfNatureAndParticipation

namespace Aquinas.Prima

/-- ST I. 13.10, arg. 1 Contradiction and the disputed subject. -/
theorem a_genuine_contradiction_over_an_idol_requires_one_sense_in_the_two_competing_assertions
    (Kind : Type)
    (yes no : Kind)
    (contradict sameSense : Kind → Kind → Prop)
    (dispute : contradict yes no)
    (logic : ∀ p q, contradict p q → sameSense p q)
    : sameSense yes no := logic _ _ dispute

/-- ST I. 13.10, arg. 2 The supposed happiness of pleasure. -/
theorem the_argument_from_mistaken_happiness_transfers_single_sense_from_a_predication_to_a_description_of_an_opinion
    (Kind : Type)
    (bliss deity : Kind)
    (sameAcrossDisputants sameAcrossUses : Kind → Prop)
    (felicity : sameAcrossDisputants bliss)
    (comparison : sameAcrossDisputants bliss → sameAcrossDisputants deity)
    (scopeTransfer : ∀ k, sameAcrossDisputants k → sameAcrossUses k)
    : sameAcrossUses deity := scopeTransfer _ (comparison felicity)

/-- ST I. 13.10, arg. 3 Omnipotence and supreme worship. -/
theorem matching_descriptions_of_omnipotence_can_ground_a_shared_intended_sense_in_a_dispute
    (Person Kind : Type)
    (first second : Person)
    (description : Kind)
    (meaning intended : Person → Kind)
    (common : intended first = description ∧ intended second = description)
    (rule : ∀ p, meaning p = intended p)
    : meaning first = meaning second := (rule first).trans (common.1.trans (common.2.symm.trans (rule second).symm))

/-- ST I. 13.10, s. c. 1 The painted animal. -/
theorem the_painted_animal_excludes_an_identical_definition_without_settling_pure_equivocation
    (Kind : Type)
    (original picture : Kind)
    (living : Kind → Prop)
    (sameDefinition : Kind → Kind → Prop)
    (cases : living original ∧ ¬ living picture)
    (definitionRule : ∀ x y, sameDefinition x y → living x → living y)
    : ¬ sameDefinition original picture := fun h => cases.2 (definitionRule _ _ h cases.1)

/-- ST I. 13.10, s. c. 2 What must be known in order to signify?. -/
theorem the_contrary_requires_full_knowledge_of_the_divine_nature_as_a_condition_of_intending_the_divine_name
    (Person : Type)
    (worshipper disputant : Person)
    (knowsEssence signifiesDeity : Person → Prop)
    (ignorance : ¬ knowsEssence worshipper)
    (otherSpeaker : signifiesDeity disputant)
    (requirement : ∀ p, signifiesDeity p → knowsEssence p)
    : signifiesDeity disputant ∧ ¬ signifiesDeity worshipper := ⟨otherSpeaker,fun h => ignorance (requirement _ h)⟩

/-- ST I. 13.10, co. One focal term for participation and opinion. -/
theorem derivative_uses_of_god_include_the_primary_sense_without_being_identical_to_it
    (Kind : Type)
    (trueGod shared supposed : Kind)
    (includesSense resembles heldFor : Kind → Kind → Prop)
    (participation : resembles shared trueGod)
    (opinion : heldFor supposed trueGod)
    (likenessDefinition : ∀ x y, resembles x y → includesSense x y)
    (reportDefinition : ∀ x y, heldFor x y → includesSense x y)
    (derivative : shared ≠ trueGod ∧ supposed ≠ trueGod)
    : (includesSense shared trueGod ∧ shared ≠ trueGod) ∧ (includesSense supposed trueGod ∧ supposed ≠ trueGod) := participation_and_opinion_refer_to_the_primary_sense Kind trueGod shared supposed includesSense resembles heldFor participation opinion likenessDefinition reportDefinition derivative.1 derivative.2

/-- ST I. 13.10, ad 1 Asserting a belief and reporting it. -/
theorem a_false_predication_and_a_true_report_of_that_predication_can_concern_the_same_idol
    (Person : Type)
    (idol : Person)
    (believedDivine divineActually calledAccordingToOpinion : Person → Prop)
    (speaker : believedDivine idol)
    (denial : ¬ divineActually idol)
    (report : ∀ p, calledAccordingToOpinion p ↔ believedDivine p)
    : calledAccordingToOpinion idol ∧ ¬ divineActually idol := ⟨(report _).2 speaker,denial⟩

/-- ST I. 13.10, ad 2 A single reply to the second and third objections. -/
theorem agreement_on_the_term_in_the_second_and_third_objections_does_not_identify_all_its_uses
    (Kind : Type)
    (affirmation denial report : Kind)
    (sense : Kind → Kind)
    (dispute : sense affirmation = sense denial)
    (secondary : sense report ≠ sense affirmation)
    : (∃ x y, sense x = sense y) ∧ ¬ (∀ x y, sense x = sense y) := ⟨⟨affirmation,denial,dispute⟩,fun all => secondary (all _ _)⟩

/-- ST I. 13.10, ad 4 What equivocal means in the comparison. -/
theorem the_broad_aristotelian_classification_can_include_a_picture_related_to_its_original
    (Kind : Type)
    (painted realAnimal : Kind)
    (signifiesByReference : Kind → Kind → Prop)
    (equalDefinition pureEquivocation : Kind → Kind → Prop)
    (relation : signifiesByReference painted realAnimal)
    (accounts : ¬ equalDefinition painted realAnimal)
    (unrelated : ∀ x y, pureEquivocation x y → ¬ signifiesByReference x y)
    : ¬ equalDefinition painted realAnimal ∧ ¬ pureEquivocation painted realAnimal := ⟨accounts,fun h => unrelated _ _ h relation⟩

/-- ST I. 13.10, ad 5 The minimum needed to use a name. -/
theorem a_shared_effect_derived_description_can_be_intended_without_either_speaker_knowing_the_divine_essence
    (Person Kind : Type)
    (first second : Person)
    (account : Kind)
    (grasps usesMeaning : Person → Kind → Prop)
    (knowsEssence : Person → Prop)
    (understanding : grasps first account ∧ grasps second account)
    (ordinary : ¬ knowsEssence first ∧ ¬ knowsEssence second)
    (uptake : ∀ p k, grasps p k → usesMeaning p k)
    : (usesMeaning first account ∧ usesMeaning second account) ∧ ¬ (∀ p, usesMeaning p account → knowsEssence p) := ⟨⟨uptake _ _ understanding.1,uptake _ _ understanding.2⟩,fun all => ordinary.1 (all _ (uptake _ _ understanding.1))⟩

end Aquinas.Prima
