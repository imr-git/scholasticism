import Scholasticism.Aquinas.ExistingAndUnderstandingWhatCanBe

namespace Aquinas.Prima

/-- ST I. 54.3, arg. 1 One name used for a spirit and a faculty. -/
theorem naming_an_angel_mind_identifies_angel_and_faculty_only_if_the_name_denotes_each_in_the_same_way
    (Kind : Type)
    (angel faculty : Kind)
    (namedMind : Kind → Prop)
    (usage : namedMind angel ∧ namedMind faculty)
    (univocal : ∀ x y, namedMind x → namedMind y → x = y)
    : angel = faculty ∧ (∀ x, namedMind x → x = angel) := by
  exact ⟨univocal _ _ usage.1 usage.2,fun x h => univocal x _ h usage.1⟩

/-- ST I. 54.3, arg. 2 The range attributed to the Boethian prohibition. -/
theorem an_additional_faculty_would_contradict_a_prohibition_on_any_simple_form_being_a_subject_of_accidents
    (Person Kind : Type)
    (angel : Person)
    (essence faculty : Kind)
    (simple : Person → Prop)
    (subjectOf : Person → Kind → Prop)
    (immaterial : simple angel)
    (accident : faculty ≠ essence → subjectOf angel faculty)
    (prohibition : ∀ x f, simple x → ¬ subjectOf x f)
    : faculty = essence ∧ ¬ subjectOf angel faculty := by
  have n := prohibition angel faculty immaterial
  exact ⟨Classical.byContradiction (fun d => n (accident d)),n⟩

/-- ST I. 54.3, arg. 3 Closeness to God and the comparison with prime matter. -/
theorem augustines_comparison_of_heaven_and_earth_requires_a_further_transfer_rule_to_identify_the_angels_power
    (Kind : Type)
    (heaven matter : Kind)
    (proximity simplicity : Kind → Nat)
    (ownPower : Kind → Prop)
    (creation : proximity matter < proximity heaven)
    (scale : ∀ x y, proximity x < proximity y → simplicity x < simplicity y)
    (identity : ownPower matter)
    (transfer : ∀ x y, simplicity x < simplicity y → ownPower x → ownPower y)
    : simplicity matter < simplicity heaven ∧ ownPower heaven := by
  have h := scale _ _ creation
  exact ⟨h,transfer _ _ h identity⟩

/-- ST I. 54.3, s. c. The three considerations in the Celestial Hierarchy. -/
theorem the_general_name_celestial_power_can_extend_to_an_order_lacking_the_special_characteristic_of_the_order_of_powers
    (Kind : Type)
    (lower orderOfPowers : Kind)
    (celestial hasPower namedPower special : Kind → Prop)
    (orders : celestial lower ∧ celestial orderOfPowers)
    (title : ∀ x, celestial x → hasPower x)
    (denomination : ∀ x, hasPower x → namedPower x)
    (ranks : ¬ special lower ∧ special orderOfPowers)
    : (namedPower lower ∧ namedPower orderOfPowers) ∧ lower ≠ orderOfPowers ∧ ¬ (∀ x, namedPower x → special x) := by
  have h := denomination _ (title _ orders.1)
  exact ⟨⟨h,denomination _ (title _ orders.2)⟩,fun e => ranks.1 (e ▸ ranks.2),fun all => ranks.1 (all _ h)⟩

/-- ST I. 54.3, s. c. What the threefold consideration requires. -/
theorem three_considerations_of_an_angel_are_really_distinct_given_their_different_principles_and_the_persistence_of_the_subject_and_faculty
    (Person Kind : Type)
    (essence faculty exercise : Person)
    (being knowing : Kind)
    (properAct : Person → Kind)
    (present : Person → Prop)
    (essential : properAct essence = being)
    (operative : properAct faculty = knowing)
    (differs : being ≠ knowing)
    (retained : present essence ∧ present faculty)
    (unexercised : ¬ present exercise)
    : essence ≠ faculty ∧ faculty ≠ exercise ∧ essence ≠ exercise := by
  have d := distinct_acts_distinguish_essence_and_power Person Kind essence faculty being knowing properAct essential operative differs
  exact ⟨d,fun e => unexercised (e ▸ retained.2),fun e => unexercised (e ▸ retained.1)⟩

/-- ST I. 54.3, co. From two actuations to two corresponding principles. -/
theorem the_distinct_acts_of_existing_and_understanding_require_distinct_principles_when_each_power_has_its_proper_act
    (Person Kind : Type)
    (angel essence faculty : Person)
    (being thinking properAct : Person → Kind)
    (openInScope : Kind → Prop)
    (truth : openInScope (thinking angel))
    (species : ¬ openInScope (being angel))
    (essential : properAct essence = being angel)
    (operative : properAct faculty = thinking angel)
    : (essence ≠ faculty ∧ properAct essence ≠ properAct faculty) ∧ thinking angel ≠ being angel := by
  have d := (the_openness_of_intellectual_operation_and_the_specific_determination_of_created_existence_yield_different_predicates Person Kind angel being thinking openInScope truth species).1.1
  have n := distinct_acts_distinguish_essence_and_power Person Kind essence faculty (being angel) (thinking angel) properAct essential operative (Ne.symm d)
  exact ⟨⟨n,fun h => d (operative.symm.trans (h.symm.trans essential))⟩,d⟩

/-- ST I. 54.3, ad 1 A name taken from a mode of knowing. -/
theorem an_angel_can_be_denominated_mind_from_all_its_cognition_while_a_human_has_both_intellectual_and_sensory_cognition
    (Person Kind : Type)
    (angel human : Person)
    (thought perception : Kind)
    (cognizes : Person → Kind → Prop)
    (intellectual : Kind → Prop)
    (angelic : ∀ f, cognizes angel f → intellectual f)
    (humanActs : cognizes human thought ∧ intellectual thought ∧ cognizes human perception ∧ ¬ intellectual perception)
    : (∃ f, cognizes human f ∧ intellectual f) ∧ ¬ (∀ f, cognizes human f → intellectual f) ∧ angel ≠ human := by
  have no := fun all : ∀ f, cognizes human f → intellectual f => humanActs.2.2.2 (all _ humanActs.2.2.1)
  exact ⟨⟨_,humanActs.1,humanActs.2.1⟩,no,fun e => no (e ▸ angelic)⟩

/-- ST I. 54.3, ad 2 Two senses of simplicity. -/
theorem two_immaterial_forms_can_differ_as_subjects_of_accidents_when_only_one_is_pure_actuality
    (Person Kind : Type)
    (god angel : Person)
    (faculty : Kind)
    (immaterial pure receptive : Person → Prop)
    (subjectOf : Person → Kind → Prop)
    (forms : immaterial god ∧ immaterial angel)
    (divine : pure god)
    (purity : ∀ x, pure x → ¬ receptive x)
    (reception : ∀ x f, subjectOf x f → receptive x)
    (property : subjectOf angel faculty)
    : (¬ subjectOf god faculty ∧ receptive angel) ∧ ¬ (∀ x f, immaterial x → ¬ subjectOf x f) := by
  exact ⟨⟨fun g => purity _ divine (reception _ _ g),reception _ _ property⟩,fun all => all _ _ forms.2 property⟩

/-- ST I. 54.3, ad 2 What follows the species and what varies by individual. -/
theorem a_property_that_varies_between_members_of_one_species_cannot_follow_from_the_species_in_the_same_way
    (Kind : Type)
    (first second : Kind)
    (species property : Kind → Prop)
    (members : species first ∧ species second)
    (variation : property first ∧ ¬ property second)
    : first ≠ second ∧ ¬ (∀ x, species x → property x) := by
  exact ⟨fun e => variation.2 (e ▸ variation.1),fun all => variation.2 (all _ members.2)⟩

/-- ST I. 54.3, ad 3 Two formal objects of potency. -/
theorem receptivity_for_substantial_being_and_capacity_for_an_accidental_operation_are_different_as_specified_by_their_acts
    (Person Kind : Type)
    (materialPotency operativePower : Person)
    (substantialBeing intellectualAct : Kind)
    (properAct : Person → Kind)
    (substantial : Kind → Prop)
    (matter : properAct materialPotency = substantialBeing)
    (operation : properAct operativePower = intellectualAct)
    (respects : substantial substantialBeing ∧ ¬ substantial intellectualAct)
    : materialPotency ≠ operativePower ∧ substantialBeing ≠ intellectualAct := by
  have d := fun e : substantialBeing = intellectualAct => respects.2 (e ▸ respects.1)
  exact ⟨distinct_acts_distinguish_essence_and_power Person Kind materialPotency operativePower substantialBeing intellectualAct properAct matter operation d,d⟩

end Aquinas.Prima
