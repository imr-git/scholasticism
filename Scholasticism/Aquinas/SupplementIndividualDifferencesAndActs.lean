import Scholasticism.Aquinas.SupplementMaturityAndMeasure

namespace Aquinas.Supplement

/-- ST Suppl. 81.3, arg. 1 The grammatical reading of Ephesians. -/
theorem the_masculine_reading_of_ephesians_would_exclude_every_other_sex_only_if_mature_person_implied_male
    (Person : Type)
    (described male : Person → Prop)
    (universal : ∀ x, described x)
    (literalSex : ∀ x, described x → male x)
    : ¬ (∃ x, ¬ male x) := fun ⟨x,h⟩ => h (literalSex x (universal x))

/-- ST Suppl. 81.3, arg. 2 The gloss on the end of rule. -/
theorem the_cessation_of_prelacy_excludes_female_resurrection_only_given_a_permanent_subordination_premise
    (Person : Type)
    (female underRule : Person → Prop)
    (cessation : ∀ x, ¬ underRule x)
    (subjection : ∀ x, female x → underRule x)
    : ∀ x, ¬ female x := fun x h => cessation x (subjection x h)

/-- ST Suppl. 81.3, arg. 3 Two senses of the intention of nature. -/
theorem the_objection_from_generation_needs_the_identification_of_particular_and_universal_intention
    (Kind : Type)
    (femaleKind : Kind)
    (unintended excluded : Kind → Prop)
    (errorOfSpecies : Kind → Prop)
    (localCause : unintended femaleKind)
    (bridge : ∀ k, unintended k → errorOfSpecies k)
    (correction : ∀ k, errorOfSpecies k → excluded k)
    : excluded femaleKind := correction _ (bridge _ localCause)

/-- ST Suppl. 81.3, s. c. 1 Augustine’s testimony about both sexes. -/
theorem augustines_affirmation_of_both_sexes_excludes_an_exclusively_male_resurrection
    (Person : Type)
    (woman : Person)
    (rises female male : Person → Prop)
    (testimony : rises woman ∧ female woman)
    (distinction : ∀ x, female x → ¬ male x)
    : ¬ (∀ x, rises x → male x) := fun h => distinction woman testimony.2 (h woman testimony.1)

/-- ST Suppl. 81.3, s. c. 2 Genesis and the scope of restoration. -/
theorem the_creation_of_woman_supplies_a_particular_instance_for_the_restoration_principle
    (Kind : Type)
    (femaleKind : Kind)
    (made belongs restored : Kind → Prop)
    (genesis : made femaleKind ∧ belongs femaleKind)
    (restoration : ∀ k, made k → belongs k → restored k)
    : ∃ k, restored k ∧ k = femaleKind := ⟨femaleKind,restoration _ genesis.1 genesis.2,rfl⟩

/-- ST Suppl. 81.3, co. Individual differences in the restored species. -/
theorem the_individuality_argument_for_stature_also_preserves_sex_difference_under_the_stated_restoration_rule
    (Person Kind : Type)
    (first second : Person)
    (sexBefore sexAfter : Person → Kind)
    (inflamed ashamed : Person → Prop)
    (difference : sexBefore first ≠ sexBefore second)
    (integrity : ∀ x, sexAfter x = sexBefore x)
    (noDesire : ∀ x, ¬ inflamed x)
    (causeOfShame : ∀ x, ashamed x → inflamed x)
    : ¬ (∀ x, sexAfter x = sexAfter first) ∧ (∀ x, ¬ ashamed x) := ⟨preserving_each_individuals_own_attribute_precludes_uniformity_when_two_original_values_differ Person Kind first second sexBefore sexAfter difference integrity,fun x h => noDesire x (causeOfShame x h)⟩

/-- ST Suppl. 81.3, ad 1 What the mature person signifies. -/
theorem spiritual_maturity_of_a_woman_is_a_counterexample_to_restricting_paul_to_the_male_sex
    (Person : Type)
    (woman : Person)
    (strength male paulApplies : Person → Prop)
    (witness : strength woman ∧ ¬ male woman)
    (signification : ∀ x, strength x → paulApplies x)
    : ¬ (∀ x, paulApplies x → male x) := fun h => witness.2 (h woman (signification woman witness.1))

/-- ST Suppl. 81.3, ad 2 The reply’s proposed measure of strength. -/
theorem strength_measured_by_merit_can_be_equal_across_different_sexes
    (Person Kind : Type)
    (a b : Person)
    (sexOf : Person → Kind)
    (merit strength : Person → Nat)
    (measure : Nat → Nat)
    (diverse : sexOf a ≠ sexOf b)
    (sameMerit : merit a = merit b)
    (rule : ∀ x, strength x = measure (merit x))
    : sexOf a ≠ sexOf b ∧ strength a = strength b := ⟨diverse,(rule a).trans ((congrArg measure sameMerit).trans (rule b).symm)⟩

/-- ST Suppl. 81.3, ad 3 The particular cause and the species. -/
theorem what_the_species_requires_need_not_be_the_end_assigned_to_an_individual_formative_cause
    (Kind : Type)
    (femaleKind : Kind)
    (localEnd requiredForSpecies universalEnd : Kind → Prop)
    (particular : ¬ localEnd femaleKind)
    (species : requiredForSpecies femaleKind)
    (general : ∀ k, requiredForSpecies k → universalEnd k)
    : universalEnd femaleKind ∧ ¬ (∀ k, universalEnd k → localEnd k) := ⟨general _ species,fun h => particular (h _ (general _ species))⟩

/-- ST Suppl. 81.4, arg. 1 The meals described by Luke and John. -/
theorem a_single_postresurrection_meal_would_generalize_only_under_a_uniform_conformity_rule
    (Person : Type)
    (christ : Person)
    (eats begets : Person → Prop)
    (gospel : eats christ)
    (uniform : eats christ → (∀ x, eats x))
    (extension : ∀ x, eats x → begets x)
    : ∀ x, eats x ∧ begets x := fun x => ⟨uniform gospel x,extension x (uniform gospel x)⟩

/-- ST Suppl. 81.4, arg. 2 The inference from organs to exercise. -/
theorem inferring_every_restored_organs_familiar_operation_requires_a_universal_exercise_principle
    (Kind : Type)
    (organ stomach : Kind)
    (restored engaged : Kind → Prop)
    (integral : restored organ ∧ restored stomach)
    (exercise : ∀ k, restored k → engaged k)
    : engaged organ ∧ engaged stomach := ⟨exercise _ integral.1,exercise _ integral.2⟩

/-- ST Suppl. 81.4, arg. 3 Beatitude of the whole person. -/
theorem the_perfection_of_a_whole_implies_activity_of_every_member_only_under_a_distributive_rule
    (Person Kind : Type)
    (person : Person)
    (belongs : Kind → Person → Prop)
    (active : Kind → Prop)
    (blessed : Person → Prop)
    (whole : blessed person)
    (distribute : ∀ k p, belongs k p → blessed p → active k)
    : ∀ k, belongs k person → active k := fun k h => distribute k person h whole

/-- ST Suppl. 81.4, arg. 4 What counts among all goods?. -/
theorem including_all_pleasure_in_perfect_joy_requires_each_distinct_kind_of_pleasure_to_be_realised
    (Kind : Type)
    (eating generation : Kind)
    (pleasant included practised : Kind → Prop)
    (examples : pleasant eating ∧ pleasant generation)
    (allPleasure : ∀ k, pleasant k → included k)
    (realization : ∀ k, included k → practised k)
    : practised eating ∧ practised generation := ⟨realization _ (allPleasure _ examples.1),realization _ (allPleasure _ examples.2)⟩

/-- ST Suppl. 81.4, s. c. 1 The dominical saying about marriage. -/
theorem matthews_denial_of_marriage_removes_the_marital_setting_of_generation
    (Person : Type)
    (marries maritalGeneration : Person → Prop)
    (matthew : ∀ x, ¬ marries x)
    (setting : ∀ x, maritalGeneration x → marries x)
    : ∀ x, ¬ maritalGeneration x := fun x h => matthew x (setting x h)

/-- ST Suppl. 81.4, s. c. 2 Two ends each for generation and nourishment. -/
theorem completed_population_and_quantity_with_no_subsequent_loss_remove_the_four_maintenance_ends
    (death populationShort loss growthShort mustGenerate mustFeed : Prop)
    (complete : ¬ death ∧ ¬ populationShort ∧ ¬ loss ∧ ¬ growthShort)
    (procreation : mustGenerate → death ∨ populationShort)
    (nutrition : mustFeed → loss ∨ growthShort)
    : ¬ mustGenerate ∧ ¬ mustFeed := ⟨fun h => (procreation h).elim complete.1 complete.2.1,fun h => (nutrition h).elim complete.2.2.1 complete.2.2.2⟩

/-- ST Suppl. 81.4, co. First perfection and the final end. -/
theorem an_operation_solely_ordered_to_acquiring_or_maintaining_bodily_integrity_is_outside_the_articles_final_mode_of_life
    (Kind : Type)
    (feeding sleep generation : Kind)
    (firstOnly reachesLast ordinary : Kind → Prop)
    (natural : firstOnly feeding ∧ firstOnly sleep ∧ firstOnly generation)
    (ends : ∀ k, firstOnly k → ¬ reachesLast k)
    (finalOrder : ∀ k, ordinary k → reachesLast k)
    : ¬ ordinary feeding ∧ ¬ ordinary sleep ∧ ¬ ordinary generation := by
  have excluded : ∀ k, firstOnly k → ¬ ordinary k := fun k hk h => ends k hk (finalOrder k h)
  exact ⟨excluded _ natural.1,excluded _ natural.2.1,excluded _ natural.2.2⟩

/-- ST Suppl. 81.4, ad 1 The evidential purpose of Christ’s meal. -/
theorem a_meal_performed_to_show_identity_can_establish_eating_without_a_need_for_food
    (Person : Type)
    (christ : Person)
    (eats needsFood demonstrates : Person → Prop)
    (meal : demonstrates christ ∧ ¬ needsFood christ)
    (sign : ∀ x, demonstrates x → eats x)
    : (∃ x, eats x ∧ ¬ needsFood x) ∧ ¬ (∀ x, eats x → needsFood x) := ⟨⟨christ,sign _ meal.1,meal.2⟩,fun h => meal.2 (h christ (sign _ meal.1))⟩

/-- ST Suppl. 81.4, ad 2 Why the organs still belong to the whole. -/
theorem a_member_can_serve_individual_integrity_even_in_the_absence_of_its_familiar_act
    (Kind : Type)
    (member : Kind)
    (manifests acts belongs : Kind → Prop)
    (role : manifests member ∧ ¬ acts member)
    (integrity : ∀ k, manifests k → belongs k)
    : (∃ k, belongs k ∧ ¬ acts k) ∧ ¬ (∀ k, manifests k → acts k) := ⟨⟨member,integrity _ role.1,role.2⟩,manifesting_a_capacity_can_give_an_organ_a_role_when_its_familiar_activity_is_absent Kind member manifests acts role⟩

/-- ST Suppl. 81.4, ad 3 How a body shares in specifically human beatitude. -/
theorem participation_through_reason_does_not_require_every_nutritive_operation_to_constitute_beatitude
    (Kind : Type)
    (eating rationalAct : Kind)
    (specific constitutive : Kind → Prop)
    (distinction : ¬ specific eating ∧ constitutive rationalAct)
    (criterion : ∀ k, constitutive k → specific k)
    : specific rationalAct ∧ ¬ constitutive eating := ⟨criterion _ distinction.2,fun h => distinction.1 (criterion _ h)⟩

/-- ST Suppl. 81.4, ad 4 Remedial pleasures and goods sought for their own sake. -/
theorem a_medicinal_pleasure_can_be_pleasant_without_being_required_for_the_final_good
    (Kind : Type)
    (remedy : Kind)
    (pleasant soughtInItself required : Kind → Prop)
    (caseOfRelief : pleasant remedy ∧ ¬ soughtInItself remedy)
    (criterion : ∀ k, required k → soughtInItself k)
    : pleasant remedy ∧ ¬ required remedy := ⟨caseOfRelief.1,fun h => caseOfRelief.2 (criterion _ h)⟩

end Aquinas.Supplement
