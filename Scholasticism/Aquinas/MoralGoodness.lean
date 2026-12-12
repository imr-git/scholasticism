import Scholasticism.Aquinas.MoralCommand

namespace Aquinas.MoralGoodness

/-- I-II.18.1. An actual deed can possess the goodness of being while lacking a perfection owed to it. -/
theorem privation_and_goodness_in_a_respect
    {Act F : Type}
    (actual goodInBeing whole : Act → Prop)
    (due has : Act → F → Prop)
    (a : Act)
    (feature : F)
    (being : ∀ x, actual x → goodInBeing x)
    (fullness : ∀ x f, whole x → due x f → has x f)
    (action : actual a)
    (owed : due a feature)
    (privation : ¬ has a feature) :
    goodInBeing a ∧ ¬ whole a := ⟨being a action, fun h => privation (fullness a feature h owed)⟩

/-- I-II.18.2. The object determines the species in which an act receives its first moral determination. -/
theorem object_gives_first_moral_determination
    {Act G S : Type}
    (object : Act → G)
    (fromObject : G → S)
    (species : Act → S)
    (suitable : S → Prop)
    (a : Act)
    (ownGood : G)
    (target : object a = ownGood)
    (formal : ∀ x, species x = fromObject (object x))
    (fitting : suitable (fromObject ownGood)) :
    suitable (species a) := by
  rw [formal, target]
  exact fitting

/-- I-II.18.3. A defect in a due circumstance defeats integral goodness even for a suitable object. -/
theorem circumstance_can_spoil_an_objectively_fitting_act
    {Act C : Type}
    (fittingObject entirelyGood : Act → Prop)
    (required observed : Act → C → Prop)
    (a : Act)
    (missing : C)
    (fitting : fittingObject a)
    (needs : required a missing)
    (omitted : ¬ observed a missing)
    (fullness : ∀ x c, entirelyGood x → required x c → observed x c) :
    fittingObject a ∧ ¬ entirelyGood a := ⟨fitting, fun h => omitted (fullness a missing h needs)⟩

/-- I-II.18.4. Even with suitable object and circumstances a defect in the end defeats complete goodness. -/
theorem end_is_a_distinct_source_of_goodness
    {Act G : Type}
    (suitableObject dueCircumstances whole : Act → Prop)
    (endOf : Act → G)
    (suitableEnd : G → Prop)
    (a : Act)
    (purpose : G)
    (object : suitableObject a)
    (circumstances : dueCircumstances a)
    (dependence : ∀ x, whole x → suitableEnd (endOf x))
    (intended : endOf a = purpose)
    (defect : ¬ suitableEnd purpose) :
    suitableObject a ∧ dueCircumstances a ∧ ¬ whole a := ⟨object, circumstances, fun h => defect (intended ▸ dependence a h)⟩

/-- I-II.18.5. Sameness of moral species preserves per se rational conformity, so contrary conformities distinguish species. -/
theorem rational_difference_distinguishes_moral_species
    {Act S : Type}
    (species : Act → S)
    (fitsReason : S → Prop)
    (good evil : Act)
    (suitable : fitsReason (species good))
    (opposed : ¬ fitsReason (species evil)) :
    species good ≠ species evil := fun same => opposed (same ▸ suitable)

/-- I-II.18.6. The intended end specifies the interior act and the exterior object specifies the material performance. -/
theorem inner_and_outer_specification
    {Act G S : Type}
    (object endOf : Act → G)
    (material formal : G → S)
    (x y : Act)
    (sameObject : object x = object y)
    (motives : formal (endOf x) ≠ formal (endOf y)) :
    material (object x) = material (object y) ∧ formal (endOf x) ≠ formal (endOf y) := ⟨congrArg material sameObject, motives⟩

/-- I-II.18.7. An accidental conjunction of theft and a further pursuit can place a single act under distinct moral species. -/
theorem accidentally_conjoined_species_can_diverge
    {Act : Type}
    (theft adulterousPurpose : Act → Prop)
    (both other : Act)
    (combined : theft both ∧ adulterousPurpose both)
    (independent : theft other ∧ ¬ adulterousPurpose other) :
    (∃ a, theft a ∧ adulterousPurpose a) ∧ ¬ (∀ a, theft a → adulterousPurpose a) := ⟨⟨both, combined⟩, fun h => independent.2 (h other independent.1)⟩

/-- I-II.18.8. An object such as lifting a straw includes neither conformity nor repugnance to the rational order in its description. -/
theorem neutral_in_species
    {G : Type}
    (containsDue containsDisorder goodInSpecies evilInSpecies : G → Prop)
    (liftingStraw : G)
    (neutral : ¬ containsDue liftingStraw ∧ ¬ containsDisorder liftingStraw)
    (specificGood : ∀ g, goodInSpecies g → containsDue g)
    (specificEvil : ∀ g, evilInSpecies g → containsDisorder g) :
    ¬ goodInSpecies liftingStraw ∧ ¬ evilInSpecies liftingStraw := ⟨fun h => neutral.1 (specificGood liftingStraw h), fun h => neutral.2 (specificEvil liftingStraw h)⟩

/-- I-II.18.9. A deliberately chosen individual instance of a neutral kind is ordered or fails to be ordered to a due end. -/
theorem individual_deliberate_act_is_not_neutral
    {Act : Type}
    (deliberated neutralInKind dueEnd dueCircumstances individuallyGood individuallyEvil : Act → Prop)
    (a : Act)
    (choice : deliberated a)
    (kind : neutralInKind a)
    (due : ∀ x, neutralInKind x → dueCircumstances x → dueEnd x → individuallyGood x)
    (otherDefect : ∀ x, deliberated x → ¬ dueCircumstances x → individuallyEvil x)
    (disorder : ∀ x, deliberated x → ¬ dueEnd x → individuallyEvil x) :
    individuallyGood a ∨ individuallyEvil a := by
  by_cases h : dueEnd a
  · by_cases c : dueCircumstances a
    · exact Or.inl (due a kind c h)
    · exact Or.inr (otherDefect a choice c)
  · exact Or.inr (disorder a choice h)

/-- I-II.18.10. The additional rational prohibition of violating a sacred place gives a theft there a further moral determination. -/
theorem sacred_place_can_specify_theft
    {Act Place : Type}
    (theft sacrilege : Act → Prop)
    (place : Act → Place)
    (sacred : Place → Prop)
    (violates : Act → Place → Prop)
    (a : Act)
    (taking : theft a)
    (holy : sacred (place a))
    (specialOrder : ∀ x p, theft x → p = place x → sacred p → violates x p)
    (classification : ∀ x p, sacred p → violates x p → sacrilege x) :
    theft a ∧ sacrilege a := ⟨taking, classification a (place a) holy (specialOrder a (place a) taking rfl holy)⟩

/-- I-II.18.11. Amount can aggravate theft while the object as another person’s property fixes the same moral species. -/
theorem degree_can_vary_without_change_of_species
    {Act S : Type}
    (takingAnother : Act → Prop)
    (species : Act → S)
    (theft : S)
    (exceeds graver : Act → Act → Prop)
    (large small : Act)
    (sameKind : ∀ x, takingAnother x → species x = theft)
    (l : takingAnother large)
    (s : takingAnother small)
    (quantity : exceeds large small)
    (gravity : ∀ x y, takingAnother x → takingAnother y → exceeds x y → graver x y) :
    species large = species small ∧ graver large small := ⟨(sameKind large l).trans (sameKind small s).symm, gravity large small l s quantity⟩

end Aquinas.MoralGoodness
