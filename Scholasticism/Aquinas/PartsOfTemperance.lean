import Scholasticism.Aquinas.FailuresOfTemperance

namespace Aquinas.PartsOfTemperance

inductive Part where
  | shame | moralBeauty | abstinence | sobriety | chastity | modestPurity
  | continence | humility | clemency | modesty
  deriving DecidableEq

inductive Relation where
  | integral | species | allied
  deriving DecidableEq

def relation : Part → Relation
  | .shame | .moralBeauty => .integral
  | .abstinence | .sobriety | .chastity | .modestPurity => .species
  | .continence | .humility | .clemency | .modesty => .allied

/-- II-II.143.1, co. Three constructed witnesses distinguish a condition of temperance, one of its proper species and an allied virtue. -/
theorem condition_species_and_allied_virtue_are_three_witnessed_relations_to_temperance :
    ∀ r : Relation, ∃ p, relation p = r := by
  intro r
  cases r with
  | integral => exact ⟨.moralBeauty, rfl⟩
  | species => exact ⟨.sobriety, rfl⟩
  | allied => exact ⟨.humility, rfl⟩

/-- II-II.143.1, arg. 1. The objector contrasts Aristotelian continence with perfect virtue and assumes the same perfection in every part. -/
theorem restricting_every_part_to_perfect_virtue_would_exclude_continence
    {V : Type}
    (perfectVirtue partOfTemperance : V → Prop)
    (continence : V)
    (lesser : ¬ perfectVirtue continence)
    (partRule : ∀ v, partOfTemperance v → perfectVirtue v) :
    ¬ partOfTemperance continence := fun h => lesser (partRule continence h)

/-- II-II.143.1, arg. 2. The objection uses the distinct matter of anger to rule out a part relation if every part must deal with tactile pleasure. -/
theorem requiring_identical_matter_would_exclude_clemency
    {V : Type}
    (tactileMatter partOfTemperance : V → Prop)
    (clemency : V)
    (anger : ¬ tactileMatter clemency)
    (sharedObject : ∀ v, partOfTemperance v → tactileMatter v) :
    ¬ partOfTemperance clemency := fun h => anger (sharedObject clemency h)

/-- II-II.143.1, arg. 3. The objector appeals to publicly observable conduct in Philippians 4 and to justice’s concern with outward deeds. -/
theorem classification_by_exterior_action_alone_would_assign_modesty_to_justice
    {V : Type}
    (regulatesExterior belongsToJustice : V → Prop)
    (modesty : V)
    (visible : regulatesExterior modesty)
    (proposedObjectRule : ∀ v, regulatesExterior v → belongsToJustice v) :
    belongsToJustice modesty := proposedObjectRule modesty visible

/-- II-II.143.1, arg. 4. Macrobius names sobriety separately where Cicero’s three displayed names do not include it. -/
theorem the_longer_lists_contain_names_absent_from_ciceros_shorter_enumeration
    {N : Type}
    (macrobian ciceronian : N → Prop)
    (sobriety : N)
    (listed : macrobian sobriety)
    (absentByName : ¬ ciceronian sobriety) :
    ¬ (∀ n, macrobian n → ciceronian n) := fun h => absentByName (h sobriety listed)

/-- II-II.143.1, ad 1. The will can govern an unruly appetite and thereby share temperance’s restraining mode while falling short of perfect temperance. -/
theorem continence_can_share_temperances_work_without_its_full_perfection
    {V : Type}
    (restrainsWill hasFullyOrderedAppetite allied : V → Prop)
    (continence : V)
    (restraint : restrainsWill continence)
    (incompleteness : ¬ hasFullyOrderedAppetite continence)
    (connection : ∀ v, restrainsWill v → allied v) :
    ∃ v, allied v ∧ ¬ hasFullyOrderedAppetite v := ⟨continence, connection continence restraint, incompleteness⟩

/-- II-II.143.1, ad 2. The reply distinguishes a common manner of governing an appetite from identity of matter. -/
theorem clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter
    {V : Type}
    (restrainingMode tactileMatter allied : V → Prop)
    (clemency : V)
    (measure : restrainingMode clemency)
    (anger : ¬ tactileMatter clemency)
    (affinity : ∀ v, restrainingMode v → allied v) :
    ∃ v, allied v ∧ ¬ tactileMatter v := ⟨clemency, affinity clemency measure, anger⟩

/-- II-II.143.1, ad 3. Modesty concerns regulation of exterior conduct while justice concerns what one owes another. -/
theorem an_exterior_act_can_be_considered_in_respect_of_measure_or_of_debt
    {A : Type}
    (exterior displaysModesty rendersStrictDebt : A → Prop)
    (gesture : A)
    (outward : exterior gesture)
    (proportion : displaysModesty gesture)
    (noStrictDebt : ¬ rendersStrictDebt gesture) :
    ∃ a, exterior a ∧ displaysModesty a ∧ ¬ rendersStrictDebt a := ⟨gesture, outward, proportion, noStrictDebt⟩

/-- II-II.143.1, ad 4. Cicero’s modesty covers regulation of corporeal movement and of external things, permitting different longer-list items to map to one term. -/
theorem the_shorter_list_can_group_different_modifications_under_modesty
    {N C : Type}
    (groupedUnder : N → C)
    (dress restraint : N)
    (modesty : C)
    (corporeal : groupedUnder dress = modesty)
    (external : groupedUnder restraint = modesty)
    (distinct : dress ≠ restraint) :
    ¬ (∀ x y, groupedUnder x = groupedUnder y → x = y) := fun h => distinct (h dress restraint (corporeal.trans external.symm))

end Aquinas.PartsOfTemperance
