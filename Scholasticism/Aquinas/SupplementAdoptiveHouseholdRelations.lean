import Scholasticism.Aquinas.SupplementAdoptionAndSuccession

namespace Aquinas.Supplement

/-- ST Suppl. 57.3. Must adoption link the two parents? (objection 1). -/
theorem denying_a_relationship_between_the_two_parents_proves_only_the_failure_of_that_particular_extension
    (E : Type)
    (firstPair otherPair : E)
    (linkedThroughAdoption : E → Prop)
    (parentsCase : ¬ linkedThroughAdoption firstPair)
    (priority : linkedThroughAdoption otherPair → linkedThroughAdoption firstPair)
    : ¬ linkedThroughAdoption otherPair := fun h => parentsCase (priority h)

/-- ST Suppl. 57.3. The adopted and natural children after emancipation (objection 2). -/
theorem a_collateral_bar_that_expires_conflicts_only_with_a_universal_requirement_of_permanence
    (E : Type)
    (pair : E)
    (barredAtFirst barredAfterEmancipation : E → Prop)
    (temporalCase : barredAtFirst pair ∧ ¬ barredAfterEmancipation pair)
    : ¬ (∀ x, barredAtFirst x → barredAfterEmancipation x) := fun h => temporalCase.2 (h pair temporalCase.1)

/-- ST Suppl. 57.3. Capacity to adopt and capacity to be related (objection 3). -/
theorem inability_to_exercise_an_office_excludes_reception_of_a_relationship_only_under_the_objections_cross_institutional_analogy
    (E : Type)
    (wife : E)
    (mayAdopt receivesRelation : E → Prop)
    (ordinaryRestriction : ¬ mayAdopt wife)
    (assumedCondition : ∀ x, receivesRelation x → mayAdopt x)
    : ¬ receivesRelation wife := fun h => ordinaryRestriction (assumedCondition wife h)

/-- ST Suppl. 57.3. Greater strength and the extension to a grandchild (objection 4). -/
theorem spiritual_kinships_greater_strength_would_limit_adoption_only_if_extent_to_descendants_followed_strength
    (E : Type)
    (spiritual legal : E)
    (strength : E → Nat)
    (reachesGrandchild : E → Prop)
    (rank : strength legal < strength spiritual)
    (spiritualCase : ¬ reachesGrandchild spiritual)
    (uniformExtension : ∀ x y, strength x < strength y → reachesGrandchild x → reachesGrandchild y)
    : ¬ reachesGrandchild legal := fun h => spiritualCase (uniformExtension legal spiritual rank h)

/-- ST Suppl. 57.3. A different comparison between kinds of kinship (contrary argument 1). -/
theorem the_contrary_uses_affinity_with_bodily_generation_as_its_respect_of_comparison
    (E : Type)
    (spiritual legal : E)
    (proximityToBodilyDescent : E → Nat)
    (extendsToOtherPerson : E → Prop)
    (rank : proximityToBodilyDescent spiritual < proximityToBodilyDescent legal)
    (precedent : extendsToOtherPerson spiritual)
    (parallel : ∀ x y, proximityToBodilyDescent x < proximityToBodilyDescent y → extendsToOtherPerson x → extendsToOtherPerson y)
    : extendsToOtherPerson legal := parallel spiritual legal rank precedent

/-- ST Suppl. 57.3. The natural and adopted children in the authority cited (contrary argument 2). -/
theorem the_authority_cited_by_lombard_supports_a_pair_beyond_the_immediate_adoptive_parent_and_child
    (E : Type)
    (naturalChild adoptedChild : E)
    (childrenOfSameAdopter forbiddenPair : E → E → Prop)
    (household : childrenOfSameAdopter naturalChild adoptedChild)
    (nicholas : ∀ x y, childrenOfSameAdopter x y → forbiddenPair x y)
    : ∃ x y, childrenOfSameAdopter x y ∧ forbiddenPair x y := ⟨naturalChild, adoptedChild, household, nicholas naturalChild adoptedChild household⟩

inductive AdoptionRelationKind where | descending | collateral | affinal
inductive SharedAdoptivePower where | remains | endedByEmancipation | endedByDeath
def reportedAdoptiveBar : AdoptionRelationKind → SharedAdoptivePower → Bool
  | .descending, _ | .affinal, _ => true
  | .collateral, .remains => true
  | .collateral, _ => false
theorem emancipation_or_death_ends_the_collateral_adoptive_bar_but_leaves_the_direct_and_affinal_categories_in_force :
    (∀ household, reportedAdoptiveBar .descending household = true ∧ reportedAdoptiveBar .affinal household = true) ∧
    reportedAdoptiveBar .collateral .remains = true ∧
    reportedAdoptiveBar .collateral .endedByEmancipation = false ∧
    reportedAdoptiveBar .collateral .endedByDeath = false :=
  ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- ST Suppl. 57.3. A difference from spiritual co-parenthood (reply 1). -/
theorem retaining_two_relations_of_parenthood_and_transferring_exclusive_household_power_do_not_support_the_same_coparental_inference
    (E : Type)
    (baptism adoption : E)
    (retainsNaturalPower transfersPower : E → Prop)
    (sacramental : retainsNaturalPower baptism ∧ ¬ transfersPower baptism)
    (legalCase : transfersPower adoption ∧ ¬ retainsNaturalPower adoption)
    : (∃ x, retainsNaturalPower x ∧ ¬ transfersPower x) ∧ (∃ x, transfersPower x ∧ ¬ retainsNaturalPower x) := ⟨⟨baptism, sacramental⟩, ⟨adoption, legalCase⟩⟩

/-- ST Suppl. 57.3. Exceptional civil competence and spiritual capacity (reply 3). -/
theorem a_princely_exception_supplies_a_counterexample_to_an_absolute_rule_about_a_womans_power_to_adopt
    (E : Type)
    (woman : E)
    (hasConcession mayAdopt : E → Prop)
    (concession : hasConcession woman)
    (rule : ∀ x, hasConcession x → mayAdopt x)
    : mayAdopt woman := rule woman concession

/-- ST Suppl. 57.3. The extent follows the pre-existing household power (reply 4). -/
theorem a_dependent_grandchild_of_an_adopted_parent_can_pass_under_the_adopters_household_power
    (E : Type)
    (adopter adopted grandchild : E)
    (hasPower : E → E → Prop)
    (dependence : hasPower adopted grandchild)
    (overAdopted : hasPower adopter adopted)
    (transmitsInThisAdoption : ∀ x, hasPower adopter adopted → hasPower adopted x → hasPower adopter x)
    : hasPower adopter grandchild := transmitsInThisAdoption grandchild overAdopted dependence

end Aquinas.Supplement
