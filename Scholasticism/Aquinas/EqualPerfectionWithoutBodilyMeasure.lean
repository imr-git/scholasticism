import Scholasticism.Aquinas.WhyTheProcessionsDoNotMultiplySonsOrSpirits

namespace Aquinas.Prima

/-- ST I. 42.1, arg. 1 Which quantities a comparison presupposes. -/
theorem excluding_magnitude_place_time_and_number_excludes_equality_only_under_the_objectors_list_of_quantities
    (Kind : Type)
    (comparison : Kind)
    (equal dimensional located temporal numbered : Kind → Prop)
    (list : ∀ c, equal c → dimensional c ∨ located c ∨ temporal c ∨ numbered c)
    (absence : ¬ dimensional comparison ∧ ¬ located comparison ∧ ¬ temporal comparison ∧ ¬ numbered comparison)
    : ¬ equal comparison := by
  intro h
  rcases list _ h with d | l | t | n
  · exact absence.1 d
  · exact absence.2.1 l
  · exact absence.2.2.1 t
  · exact absence.2.2.2 n

/-- ST I. 42.1, arg. 2 Common form and equal possession. -/
theorem the_inference_from_shared_form_to_mere_similarity_requires_excluding_equality_as_a_further_comparison
    (Person Kind : Type)
    (father son : Person)
    (form : Person → Kind)
    (similar equal : Person → Person → Prop)
    (shared : form father = form son)
    (likeness : ∀ x y, form x = form y → similar x y)
    (exclusion : ∀ x y, similar x y → ¬ equal x y)
    : similar father son ∧ ¬ equal father son := by
  have h := likeness _ _ shared
  exact ⟨h,exclusion _ _ h⟩

/-- ST I. 42.1, arg. 3 A verbal expression of becoming equal. -/
theorem treating_every_equal_as_receiving_equality_from_the_other_would_make_the_images_asymmetry_an_obstacle_to_mutual_equality
    (Person : Type)
    (father son : Person)
    (equal receivesFrom : Person → Person → Prop)
    (source : receivesFrom son father ∧ ¬ receivesFrom father son)
    (transfer : ∀ p q, equal p q → receivesFrom p q)
    : ¬ equal father son ∧ ¬ (equal son father ∧ equal father son) := by
  have h := fun j => source.2 (transfer _ _ j)
  exact ⟨h,fun j => h j.2⟩

/-- ST I. 42.1, arg. 4 Are all relations personal distinctions. -/
theorem classifying_every_relational_description_as_a_distinguishing_personal_relation_would_preclude_a_common_equality
    (Kind : Type)
    (equality : Kind)
    (relative distinguishing common : Kind → Prop)
    (comparison : relative equality)
    (allPersonal : ∀ x, relative x → distinguishing x)
    (limit : ∀ x, distinguishing x → ¬ common x)
    : distinguishing equality ∧ ¬ common equality := by
  have h := allPersonal _ comparison
  exact ⟨h,limit _ h⟩

/-- ST I. 42.1, s. c. The mutual comparison in the confession. -/
theorem the_creeds_unrestricted_mutual_equality_applies_to_each_pair_including_the_spirit
    (Person : Type)
    (father son spirit : Person)
    (divine : Person → Prop)
    (equal coeternal : Person → Person → Prop)
    (members : divine father ∧ divine son ∧ divine spirit)
    (different : father ≠ son ∧ spirit ≠ son)
    (creed : ∀ p q, divine p → divine q → p ≠ q → equal p q ∧ coeternal p q)
    : (equal father son ∧ equal son father) ∧ equal spirit son ∧ coeternal spirit son := by
  exact ⟨⟨(creed _ _ members.1 members.2.1 different.1).1,(creed _ _ members.2.1 members.1 (Ne.symm different.1)).1⟩,creed _ _ members.2.2 members.2.1 different.2⟩

/-- ST I. 42.1, co. What grounds equality in the three. -/
theorem differing_degrees_of_essential_greatness_would_contradict_the_numerical_unity_of_the_divine_nature
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (measure : Kind → Nat)
    (greatness : Person → Nat)
    (natureOne : nature father = nature son)
    (simplicity : ∀ p, greatness p = measure (nature p))
    : greatness father = greatness son ∧ ¬ (greatness father < greatness son ∨ greatness son < greatness father) := by
  have e := (simplicity father).trans ((congrArg measure natureOne).trans (simplicity son).symm)
  exact ⟨e,by rw [e]; simp⟩

/-- ST I. 42.1, co. Augustine’s comparison with moral fortitude. -/
theorem augustines_comparison_using_connected_virtues_yields_equal_prudence_in_the_human_case_and_equality_of_perfections_in_the_simple_case
    (Person Kind : Type)
    (humanA humanB father son : Person)
    (prudence prudentCourage fortitude : Person → Nat)
    (nature : Person → Kind)
    (perfection : Kind → Nat)
    (equalCourage : fortitude humanA = fortitude humanB)
    (informs : ∀ p q, prudence p < prudence q → prudentCourage p < prudentCourage q)
    (moral : ∀ p q, prudentCourage p < prudentCourage q → fortitude p < fortitude q)
    (divine : nature father = nature son)
    : prudence humanA = prudence humanB ∧ perfection (nature father) = perfection (nature son) := by
  have h := Lombard.equal_moral_fortitude_requires_equal_prudence_when_the_quality_of_courage_depends_on_its_prudence humanA humanB prudence prudentCourage fortitude equalCourage informs moral
  exact ⟨h.1,congrArg perfection divine⟩

/-- ST I. 42.1, ad 1 The magnitude of a form. -/
theorem an_increase_in_perfection_can_increase_spiritual_greatness_without_increasing_dimensional_bulk
    (Kind : Type)
    (first later : Kind)
    (bulk perfection greatness : Kind → Nat)
    (body : bulk first = bulk later)
    (better : perfection first < perfection later)
    (measure : ∀ k, greatness k = perfection k)
    : greatness first < greatness later ∧ ¬ (∀ x y, bulk x = bulk y → greatness x = greatness y) := by
  have h : greatness first < greatness later := by rw [measure,measure]; exact better
  exact ⟨h,fun law => Nat.ne_of_lt h (law _ _ body)⟩

/-- ST I. 42.1, ad 1 Magnitude, eternity and power. -/
theorem one_root_perfection_yields_no_excess_in_its_essential_measure_and_its_two_effects
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (magnitude duration ability : Kind → Nat)
    (one : nature father = nature son)
    : magnitude (nature father) = magnitude (nature son) ∧ duration (nature father) = duration (nature son) ∧ ability (nature father) = ability (nature son) := ⟨congrArg magnitude one,congrArg duration one,congrArg ability one⟩

/-- ST I. 42.1, ad 2 What equality adds to likeness. -/
theorem air_and_fire_can_share_heat_unequally_whereas_the_father_and_son_have_one_perfection_equally
    (Person Kind : Type)
    (air fire father son : Person)
    (form : Person → Kind)
    (intensity : Person → Nat)
    (heat : form air = form fire ∧ intensity air < intensity fire)
    (divine : form father = form son ∧ intensity father = intensity son)
    : (form father = form son ∧ intensity father = intensity son) ∧ ¬ (∀ x y, form x = form y → intensity x = intensity y) := ⟨divine,fun all => Nat.ne_of_lt heat.2 (all _ _ heat.1)⟩

/-- ST I. 42.1, ad 3 The Image receives what makes it equal. -/
theorem equality_reverses_as_an_adjective_although_the_verb_of_received_equality_does_not
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equalInPerfection receivesFrom : Person → Person → Prop)
    (shared : nature father = nature son)
    (ground : ∀ x y, nature x = nature y → equalInPerfection x y)
    (origin : receivesFrom son father)
    (underived : ¬ receivesFrom father son)
    : (equalInPerfection father son ∧ equalInPerfection son father) ∧ ¬ (∀ x y, equalInPerfection x y → receivesFrom x y) := by
  have h := Lombard.the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin father son nature equalInPerfection receivesFrom shared ground origin underived
  exact ⟨⟨h.1.2,h.1.1⟩,fun law => h.2.2 (law _ _ h.1.2)⟩

/-- ST I. 42.1, ad 3 Dionysius’s separate restriction. -/
theorem the_derived_likeness_of_a_creature_to_its_cause_has_a_direction_that_resemblance_in_a_common_form_need_not_have
    (Person : Type)
    (cause effect : Person)
    (receivesFrom resemblesAsDerived : Person → Person → Prop)
    (derivation : receivesFrom effect cause ∧ ¬ receivesFrom cause effect)
    (criterion : ∀ x y, resemblesAsDerived x y ↔ receivesFrom x y)
    : (resemblesAsDerived effect cause ∧ ¬ resemblesAsDerived cause effect) ∧ ¬ (∀ p q, resemblesAsDerived p q → resemblesAsDerived q p) := by
  have pos := (criterion _ _).2 derivation.1
  have neg := fun h => derivation.2 ((criterion _ _).1 h)
  exact ⟨⟨pos,neg⟩,fun symm => neg (symm _ _ pos)⟩

/-- ST I. 42.1, ad 4 A relative appellation. -/
theorem two_distinct_persons_with_one_essential_measure_can_be_called_equal_without_an_extra_personal_mark
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equalInGod : Person → Person → Prop)
    (persons : father ≠ son)
    (one : nature father = nature son)
    (account : ∀ p q, equalInGod p q ↔ p ≠ q ∧ nature p = nature q)
    : (equalInGod father son ∧ equalInGod son father) ∧ ¬ equalInGod father father := ⟨⟨(account _ _).2 ⟨persons,one⟩,(account _ _).2 ⟨Ne.symm persons,one.symm⟩⟩,fun h => ((account _ _).1 h).1 rfl⟩

/-- ST I. 42.1, ad 4 Why another mediating relation adds nothing. -/
theorem reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation
    (Kind : Type)
    (relationAt : Nat → Kind)
    (needsFurther : Kind → Prop)
    (groundedAt : Nat → Prop)
    (rule : ∀ n, groundedAt n → needsFurther (relationAt n))
    (mediators : ∀ n, needsFurther (relationAt n) → groundedAt (n+1))
    (beginning : groundedAt 0)
    : (∀ n, groundedAt n) ∧ ¬ (∃ n, groundedAt n ∧ ¬ groundedAt (n+1)) := by
  have all : ∀ n, groundedAt n := by
    intro n
    induction n with
    | zero => exact beginning
    | succ n prior => exact mediators n (rule n prior)
  exact ⟨all,fun ⟨n,_,no⟩ => no (all (n+1))⟩

end Aquinas.Prima
