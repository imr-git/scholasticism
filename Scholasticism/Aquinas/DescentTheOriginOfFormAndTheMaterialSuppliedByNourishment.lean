import Scholasticism.Lombard.SanctificationAndDivineAgencyArguments
import Scholasticism.Aquinas.ThePortionsOfAMealAndTheContinuityOfTheLivingBody

namespace Aquinas.Prima

/-- ST I. 119.2, arg. 1 John of Damascus on generation. -/
theorem being_from_the_substance_of_a_parent_does_not_require_that_the_material_was_once_an_actual_part_of_a_completed_organ
    (Material : Type)
    (portion : Material)
    (fromParent potentialForParent actualMember : Material → Prop)
    (source : fromParent portion ∧ potentialForParent portion)
    (phase : ¬ actualMember portion)
    : (fromParent portion ∧ potentialForParent portion ∧ ¬ actualMember portion) ∧ ¬ (∀ x, fromParent x → actualMember x) := by
  exact ⟨⟨source.1,source.2,phase⟩,fun all => phase (all _ source.1)⟩

/-- ST I. 119.2, arg. 2 What comes from a grandfather?. -/
theorem resemblance_to_a_grandparent_does_not_require_that_this_food_was_previously_in_the_grandparent
    (Ancestor Material : Type)
    (grandparent : Ancestor)
    (meal : Material)
    (formativeSource : Ancestor → Prop)
    (previouslyIn : Material → Ancestor → Prop)
    (ancestry : formativeSource grandparent)
    (newFood : ¬ previouslyIn meal grandparent)
    : (formativeSource grandparent ∧ ¬ previouslyIn meal grandparent) ∧ ¬ (∀ a, formativeSource a → previouslyIn meal a) := by
  exact ⟨⟨ancestry,newFood⟩,fun all => newFood (all _ ancestry)⟩

/-- ST I. 119.2, arg. 3 The ox or pig supplying the food. -/
theorem an_animal_that_supplies_food_need_not_belong_to_the_familial_chain_of_the_person_nourished
    (Source : Type)
    (ancestor foodAnimal : Source)
    (contributes belongsToLineage : Source → Prop)
    (animal : contributes foodAnimal ∧ ¬ belongsToLineage foodAnimal)
    (family : belongsToLineage ancestor)
    : (contributes foodAnimal ∧ belongsToLineage ancestor ∧ ancestor ≠ foodAnimal) ∧ ¬ (∀ x, contributes x → belongsToLineage x) := by
  exact ⟨⟨animal.1,family,fun eq => animal.2 (eq ▸ family)⟩,fun all => animal.2 (all _ animal.1)⟩

/-- ST I. 119.2, arg. 4 Augustine’s two descriptions of descent. -/
theorem being_in_an_ancestor_by_origin_must_be_distinguished_from_the_actual_presence_of_this_individuals_material_and_proximate_formative_power
    (Human : Type)
    (remote : Human)
    (originalSource containsStrictMatter containsProximate : Human → Prop)
    (genealogy : originalSource remote)
    (individual : ¬ containsStrictMatter remote ∧ ¬ containsProximate remote)
    : (originalSource remote ∧ ¬ containsStrictMatter remote ∧ ¬ containsProximate remote) ∧ ¬ (∀ x, originalSource x → containsStrictMatter x ∧ containsProximate x) := by
  exact ⟨⟨genealogy,individual⟩,fun all => individual.1 (all _ genealogy).1⟩

/-- ST I. 119.2, s. c. Aristotle’s classification of residues. -/
theorem aristotles_residue_of_useful_nourishment_is_distinguished_from_both_waste_and_a_dissolved_member
    (Portion : Type)
    (sample : Portion)
    (useful waste dissolved : Portion → Prop)
    (division : useful sample ∨ waste sample ∨ dissolved sample)
    (servesGeneration : ¬ waste sample)
    (intact : ¬ dissolved sample)
    : useful sample ∧ ¬ (waste sample ∨ dissolved sample) := by
  exact ⟨division.elim id (fun h => False.elim (h.elim servesGeneration intact)),fun h => h.elim servesGeneration intact⟩

/-- ST I. 119.2, co. Common material before the part is specified. -/
theorem the_capacity_to_generate_the_whole_precedes_determination_to_one_member_in_the_proposed_account
    (Material : Type)
    (portion : Material)
    (fromFood specific whole suitable : Material → Prop)
    (supplied : fromFood portion)
    (scope : whole portion)
    (restriction : ∀ x, whole x → ¬ specific x)
    (source : ∀ x, fromFood x → whole x → suitable x)
    : (suitable portion ∧ ¬ specific portion ∧ fromFood portion) ∧ ¬ (∀ x, suitable x → specific x) := by
  have h := the_generative_material_is_potential_to_the_whole_in_aquinas_account Material portion fromFood specific whole suitable supplied scope restriction source
  exact ⟨⟨h.1,h.2,supplied⟩,fun all => h.2 (all _ h.1)⟩

/-- ST I. 119.2, co. The alternatives for matter taken from the members. -/
theorem each_horn_of_the_dissolved_member_proposal_fails_to_explain_the_power_to_generate_an_entire_animal
    (Fragment : Type)
    (proposed : Fragment)
    (loses retained allParts generatesWhole division : Fragment → Prop)
    (cases : loses proposed ∨ retained proposed ∨ allParts proposed)
    (corruption : ∀ x, loses x → ¬ generatesWhole x)
    (part : ∀ x, retained x → ¬ generatesWhole x)
    (miniature : ∀ x, allParts x → division x)
    (different : ¬ division proposed)
    : ¬ generatesWhole proposed ∧ ¬ allParts proposed := by
  have n : ¬ allParts proposed := fun h => different (miniature _ h)
  exact ⟨cases.elim (corruption _) (fun h => h.elim (part _) (fun bad => False.elim (n bad))),n⟩

/-- ST I. 119.2, co. The agent from which the capacity is derived. -/
theorem the_capacities_of_a_material_instrument_and_of_the_living_principal_have_distinct_sources_in_the_printed_sentence
    (Agent Effect : Type)
    (parent instrument : Agent)
    (child : Effect)
    (communicates : Agent → Agent → Prop)
    (produces principally : Agent → Effect → Prop)
    (power : communicates parent instrument)
    (operation : produces instrument child)
    (source : ∀ x y e, communicates x y → produces y e → principally x e)
    (distinct : ¬ principally instrument child)
    : (produces instrument child ∧ principally parent child ∧ parent ≠ instrument) ∧ ¬ (∀ x e, produces x e → principally x e) := by
  exact the_effect_of_a_generated_animal_can_be_attributed_to_its_parents_living_power_and_to_the_instrument_that_receives_it Agent Effect parent instrument child communicates produces principally power operation source distinct

/-- ST I. 119.2, co. The numerical condition in Aristotle’s sign. -/
theorem greater_expenditure_on_bodily_maintenance_leaves_less_nutritive_surplus_given_an_equal_total_supply
    (maintenanceA maintenanceB residualA residualB : Nat)
    (sameSupply : maintenanceA + residualA = maintenanceB + residualB)
    (greater : maintenanceA < maintenanceB)
    : residualB < residualA ∧ residualA ≠ residualB := by omega

/-- ST I. 119.2, ad 1 The parent as source and as terminus of assimilation. -/
theorem two_distinct_relations_to_the_parent_can_explain_damascenes_expression_without_the_prior_removal_of_a_part
    (Material : Type)
    (m : Material)
    (powerFrom couldNourish actuallyMember naturalGeneration : Material → Prop)
    (source : powerFrom m ∧ couldNourish m)
    (meaning : ∀ x, powerFrom x → couldNourish x → naturalGeneration x)
    (before : ¬ actuallyMember m)
    : (naturalGeneration m ∧ ¬ actuallyMember m) ∧ ¬ (∀ x, naturalGeneration x → actuallyMember x) := by
  have h := meaning _ source.1 source.2
  exact ⟨⟨h,before⟩,fun all => before (all _ h)⟩

/-- ST I. 119.2, ad 2 A relation transmitted through the parent. -/
theorem a_formative_influence_can_reach_a_descendant_through_an_intervening_parent_while_the_same_material_was_absent_from_the_grandparent
    (Human : Type)
    (grandparent parent child : Human)
    (derives : Human → Human → Prop)
    (earlierMaterial : Human → Human → Prop)
    (first : derives grandparent parent)
    (next : derives parent child)
    (route : ∀ x y z, derives x y → derives y z → derives x z)
    (late : ¬ earlierMaterial child grandparent)
    : (derives grandparent child ∧ ¬ earlierMaterial child grandparent) ∧ ¬ (∀ x y, derives x y → earlierMaterial y x) := by
  have h := route _ _ _ first next
  exact ⟨⟨h,late⟩,fun all => late (all _ _ h)⟩

/-- ST I. 119.2, ad 3 Formal descent and kinship. -/
theorem the_food_animals_material_contribution_preserves_the_distinction_between_a_dietary_source_and_a_relative
    (Being : Type)
    (animal parent : Being)
    (feeds descent relative : Being → Prop)
    (source : feeds animal ∧ ¬ descent animal)
    (family : relative parent)
    (criterion : ∀ x, relative x → descent x)
    : (feeds animal ∧ ¬ relative animal ∧ descent parent) ∧ ¬ (∀ x, feeds x → relative x) := by
  have n : ¬ relative animal := fun h => source.2 (criterion _ h)
  exact ⟨⟨source.1,n,criterion _ family⟩,fun all => n (all _ source.1)⟩

/-- ST I. 119.2, ad 4 The origin of Christ and the comparison with Levi. -/
theorem common_bodily_descent_does_not_transfer_the_mode_of_ordinary_generation_to_christ
    (Human : Type)
    (levi christ : Human)
    (lineage seminal tithed : Human → Prop)
    (stock : lineage levi ∧ lineage christ)
    (ordinary : seminal levi)
    (extraordinary : ¬ seminal christ)
    (necessary : ∀ p, tithed p → seminal p)
    (attribution : ∀ p, lineage p → seminal p → tithed p)
    : (lineage christ ∧ ¬ seminal christ ∧ ¬ tithed christ) ∧ tithed levi ∧ ¬ (∀ x, lineage x → seminal x) := by
  have h := Lombard.levi_and_christ_share_lineage_without_sharing_the_levitical_tithe levi christ lineage seminal tithed stock ordinary extraordinary necessary attribution
  exact ⟨⟨stock.2,extraordinary,h.1.2⟩,h.1.1,fun all => extraordinary (all _ stock.2)⟩

end Aquinas.Prima
