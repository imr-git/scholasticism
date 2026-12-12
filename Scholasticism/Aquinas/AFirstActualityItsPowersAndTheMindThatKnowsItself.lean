import Scholasticism.Aquinas.TheWholeSoulInTheWholeBodyAndInEachLivingPart
import Scholasticism.Lombard.CreatedVestigeArguments

namespace Aquinas.Prima

/-- ST I. 77.1, arg. 1 One life in three relations. -/
theorem identifying_three_faculties_from_a_common_life_requires_the_sameness_of_essence_to_determine_the_relation_named
    (Person Kind : Type)
    (memory understanding will : Person)
    (life : Person → Kind)
    (one : life memory = life understanding ∧ life understanding = life will)
    (proposed : ∀ p q, life p = life q → p = q)
    : (memory = understanding ∧ understanding = will) ∧ memory = will := by
  have h := proposed _ _ one.1
  have k := proposed _ _ one.2
  exact ⟨⟨h,k⟩,h.trans k⟩

/-- ST I. 77.1, arg. 2 The comparison with prime matter. -/
theorem the_lower_status_of_prime_matter_gives_the_soul_identity_with_its_power_only_if_that_identity_increases_with_rank
    (Kind : Type)
    (matter soul : Kind)
    (rank : Kind → Nat)
    (equalsPotency : Kind → Prop)
    (matterCase : equalsPotency matter)
    (excellence : rank matter < rank soul)
    (carries : ∀ x y, equalsPotency x → rank x < rank y → equalsPotency y)
    : equalsPotency soul ∧ matter ≠ soul := by
  exact ⟨carries _ _ matterCase excellence,fun e => Nat.lt_irrefl _ (e ▸ excellence)⟩

/-- ST I. 77.1, arg. 3 Degrees of heat and the indivisibility of a species. -/
theorem the_ungraded_nature_of_a_substantial_form_would_entail_identity_with_its_power_only_if_the_argument_transfers_identity_upward
    (Kind : Type)
    (heat soul : Kind)
    (graded isOwnStrength : Kind → Prop)
    (quality : graded heat ∧ isOwnStrength heat)
    (simplicity : ¬ graded soul)
    (extension : ∀ x y, graded x → isOwnStrength x → ¬ graded y → isOwnStrength y)
    : isOwnStrength soul ∧ heat ≠ soul := by
  exact ⟨extension _ _ quality.1 quality.2 simplicity,fun e => simplicity (e ▸ quality.1)⟩

/-- ST I. 77.1, arg. 4 That by which we first sense. -/
theorem identifying_every_principle_by_which_we_act_would_collapse_the_first_and_proximate_principles_of_sight
    (Person Kind : Type)
    (soul sight : Person)
    (seeing : Kind)
    (byWhich : Person → Kind → Prop)
    (first : byWhich soul seeing)
    (proximate : byWhich sight seeing)
    (one : ∀ x y e, byWhich x e → byWhich y e → x = y)
    : soul = sight ∧ (∀ p, byWhich p seeing → p = soul) := by
  exact ⟨one _ _ _ first proximate,fun p h => one _ _ _ h first⟩

/-- ST I. 77.1, arg. 5 Augustine’s comparison with color. -/
theorem love_of_another_person_rules_out_treating_its_objects_as_one_colored_body_bounds_its_own_individual_color
    (Kind : Type)
    (mind neighbor : Kind)
    (loves : Kind → Kind → Prop)
    (selfLove : loves mind mind)
    (otherLove : loves mind neighbor)
    (other : neighbor ≠ mind)
    : (∃ x, loves mind x ∧ x ≠ mind) ∧ ¬ (∀ x, loves mind x → x = mind) ∧ (∃ x y, loves mind x ∧ loves mind y ∧ x ≠ y) := by
  exact ⟨⟨neighbor,otherLove,other⟩,fun all => other (all _ otherLove),⟨neighbor,mind,otherLove,selfLove,other⟩⟩

/-- ST I. 77.1, arg. 6 A form free from material composition. -/
theorem to_rule_out_any_added_power_by_the_souls_immateriality_one_must_rule_out_any_accidental_subject_among_immaterial_forms
    (Person Kind : Type)
    (soul : Person)
    (faculty : Kind)
    (immaterial : Person → Prop)
    (received externalPower : Person → Kind → Prop)
    (simplicity : immaterial soul)
    (generalization : ∀ s f, immaterial s → ¬ received s f)
    (added : ∀ s f, externalPower s f → received s f)
    : ¬ received soul faculty ∧ ¬ externalPower soul faculty := by
  have n := generalization soul faculty simplicity
  exact ⟨n,fun h => n (added _ _ h)⟩

/-- ST I. 77.1, arg. 7 Specific differences and their signs. -/
theorem the_use_of_rational_in_a_definition_would_make_the_power_essential_if_the_power_itself_constituted_the_specific_difference
    (Kind : Type)
    (reason : Kind)
    (constitutesDifference accident essential : Kind → Prop)
    (identification : constitutesDifference reason)
    (nonground : ∀ f, constitutesDifference f → ¬ accident f)
    (division : ∀ f, essential f ∨ accident f)
    : essential reason ∧ ¬ accident reason := by
  have n := nonground _ identification
  exact ⟨(division _).resolve_right n,n⟩

/-- ST I. 77.1, s. c. What the Celestial Hierarchy names. -/
theorem the_distinction_between_essence_power_and_exercise_reaches_a_human_soul_given_the_additional_premise_about_created_spirits
    (Person Kind : Type)
    (spirit human : Person)
    (essence power operation : Person → Kind)
    (inScope : Person → Prop)
    (intelligences : inScope spirit)
    (lower : inScope human)
    (distinction : ∀ s, inScope s → essence s ≠ power s ∧ power s ≠ operation s)
    : (essence spirit ≠ power spirit ∧ power spirit ≠ operation spirit) ∧ (essence human ≠ power human ∧ power human ≠ operation human) := by
  exact ⟨distinction _ intelligences,distinction _ lower⟩

/-- ST I. 77.1, co. The category of a power and its act. -/
theorem a_power_specified_by_an_operation_outside_the_category_of_substance_cannot_be_the_substantial_essence
    (Person Kind : Type)
    (essence power : Person)
    (operation : Kind)
    (substantial : Person → Prop)
    (substantialAct : Kind → Prop)
    (orderedTo : Person → Kind → Prop)
    (soul : substantial essence)
    (activity : ¬ substantialAct operation)
    (directed : orderedTo power operation)
    (classification : ∀ p e, orderedTo p e → (substantial p ↔ substantialAct e))
    : (¬ substantial power ∧ essence ≠ power) ∧ ¬ (∀ p, orderedTo p operation → substantial p) := by
  have n := fun h => activity ((classification _ _ directed).1 h)
  exact ⟨⟨n,fun e => n (e ▸ soul)⟩,fun all => n (all _ directed)⟩

/-- ST I. 77.1, co. The living subject between its operations. -/
theorem a_living_sleeper_with_sight_available_but_unexercised_distinguishes_the_first_actuality_from_the_immediate_principle_of_seeing
    (Person Kind : Type)
    (soul sight : Person)
    (sleeper : Kind)
    (presentIn : Person → Kind → Prop)
    (seeing : Kind → Prop)
    (alive : presentIn soul sleeper)
    (possession : presentIn sight sleeper)
    (rest : ¬ seeing sleeper)
    (immediate : soul = sight → (∀ x, presentIn soul x → seeing x))
    : soul ≠ sight ∧ (presentIn soul sleeper ∧ presentIn sight sleeper ∧ ¬ seeing sleeper) ∧ ¬ (∀ x, presentIn sight x → seeing x) := by
  have h := a_living_subject_can_lack_a_second_actuality Person Kind soul sight sleeper presentIn seeing alive rest immediate
  exact ⟨h,⟨alive,possession,rest⟩,fun all => rest (all _ possession)⟩

/-- ST I. 77.1, ad 1 What it is that the mind knows and loves. -/
theorem self_knowledge_and_self_love_can_have_the_very_same_substantial_object_while_their_relations_differ
    (Kind : Type)
    (self other : Kind)
    (known loved : Kind → Prop)
    (reflexive : known self ∧ loved self)
    (contrast : known other ∧ ¬ loved other)
    : (known self ∧ loved self) ∧ ¬ (∀ x, known x ↔ loved x) ∧ self ≠ other := by
  exact ⟨reflexive,fun all => contrast.2 ((all _).1 contrast.1),fun e => contrast.2 (e ▸ reflexive.2)⟩

/-- ST I. 77.1, ad 1 An alternative reading through three senses of whole. -/
theorem a_universal_whole_an_integral_whole_and_a_whole_of_power_differ_in_which_completenesses_belong_to_a_part
    (Kind : Type)
    (universal integral potential : Kind)
    (essenceComplete powerComplete : Kind → Prop)
    (animal : essenceComplete universal ∧ powerComplete universal)
    (house : ¬ essenceComplete integral ∧ ¬ powerComplete integral)
    (faculty : essenceComplete potential ∧ ¬ powerComplete potential)
    : (universal ≠ integral ∧ universal ≠ potential ∧ potential ≠ integral) ∧ ¬ (∀ x, essenceComplete x → powerComplete x) := by
  exact ⟨⟨fun e => house.1 (e ▸ animal.1),fun e => faculty.2 (e ▸ animal.2),fun e => house.1 (e ▸ faculty.1)⟩,fun all => faculty.2 (all _ faculty.1)⟩

/-- ST I. 77.1, ad 2 What each potency is for. -/
theorem prime_matters_capacity_for_substantial_form_and_the_souls_capacity_for_an_operation_have_different_specifying_acts
    (Person Kind : Type)
    (matter faculty : Person)
    (being thinking : Kind)
    (actOf : Person → Kind)
    (substantial : Kind → Prop)
    (material : actOf matter = being)
    (operational : actOf faculty = thinking)
    (sorts : substantial being ∧ ¬ substantial thinking)
    : (matter ≠ faculty ∧ being ≠ thinking) ∧ ¬ (∀ p q, actOf p = actOf q) := by
  have h := receptivity_for_substantial_being_and_capacity_for_an_accidental_operation_are_different_as_specified_by_their_acts Person Kind matter faculty being thinking actOf substantial material operational sorts
  exact ⟨h,fun all => h.2 (material.symm.trans ((all _ _).trans operational))⟩

/-- ST I. 77.1, ad 3 What is hot and what heats. -/
theorem the_composite_exists_by_its_substantial_form_and_acts_through_a_power_which_depends_on_that_form
    (Kind : Type)
    (first second : Kind)
    (isFire : Kind → Prop)
    (heat : Kind → Nat)
    (persists : isFire first ∧ isFire second)
    (varies : heat first < heat second)
    : (isFire first ∧ isFire second ∧ heat first ≠ heat second) ∧ ¬ (∀ x y, isFire x → isFire y → heat x = heat y) := by
  have d := Nat.ne_of_lt varies
  exact ⟨⟨persists.1,persists.2,d⟩,fun all => d (all _ _ persists.1 persists.2)⟩

/-- ST I. 77.1, ad 4 Two orders of causal priority. -/
theorem a_substantial_first_principle_of_seeing_can_ground_its_distinct_proximate_principle
    (Person Kind : Type)
    (soul vision : Person)
    (seeing : Kind)
    (grounded : Person → Person → Prop)
    (first proximate : Person → Kind → Prop)
    (power : proximate vision seeing)
    (foundation : grounded vision soul)
    (priority : ∀ x y e, grounded x y → proximate x e → first y e)
    (distinct : vision ≠ soul)
    : (first soul seeing ∧ proximate vision seeing) ∧ ¬ (∀ x y, first x seeing → proximate y seeing → y = x) := by
  have h := priority _ _ _ foundation power
  exact ⟨⟨h,power⟩,fun all => distinct (all _ _ h power)⟩

/-- ST I. 77.1, ad 5 Two meanings of accident. -/
theorem a_natural_property_outside_the_essence_can_be_an_accident_as_a_category_and_fail_to_be_an_accident_among_the_five_predicables
    (Kind : Type)
    (power : Kind)
    (inSubject essential follows categoryAccident predicableAccident : Kind → Prop)
    (features : inSubject power ∧ ¬ essential power ∧ follows power)
    (category : ∀ x, categoryAccident x ↔ inSubject x)
    (predicable : ∀ x, predicableAccident x ↔ ¬ essential x ∧ ¬ follows x)
    : (categoryAccident power ∧ ¬ predicableAccident power) ∧ ¬ (∀ x, categoryAccident x → predicableAccident x) := by
  have a := (category _).2 features.1
  have n := fun h => ((predicable _).1 h).2 features.2.2
  exact ⟨⟨a,n⟩,fun all => n (all _ a)⟩

/-- ST I. 77.1, ad 5 The lover and the thing loved. -/
theorem one_act_of_love_can_have_an_external_object_while_the_lover_remains_its_subject
    (Person Kind : Type)
    (lover other : Person)
    (act : Kind)
    (subjectOf : Kind → Person)
    (lovesBy : Kind → Person → Prop)
    (bearer : subjectOf act = lover)
    (objects : lovesBy act lover ∧ lovesBy act other)
    (distinct : lover ≠ other)
    : (lovesBy act other ∧ subjectOf act ≠ other) ∧ ¬ (∀ e x, lovesBy e x → subjectOf e = x) := by
  have d := fun h => distinct (bearer.symm.trans h)
  exact ⟨⟨objects.2,d⟩,fun all => d (all _ _ objects.2)⟩

/-- ST I. 77.1, ad 6 Boethius’s theological context. -/
theorem an_immaterial_soul_with_receptivity_differs_from_pure_act_in_its_capacity_to_be_a_subject_of_a_property
    (Person Kind : Type)
    (god soul : Person)
    (power : Kind)
    (immaterial pure receptive : Person → Prop)
    (subjectOf : Person → Kind → Prop)
    (forms : immaterial god ∧ immaterial soul)
    (divine : pure god)
    (purity : ∀ x, pure x → ¬ receptive x)
    (reception : ∀ x f, subjectOf x f → receptive x)
    (property : subjectOf soul power)
    : (¬ subjectOf god power ∧ receptive soul) ∧ god ≠ soul ∧ ¬ (∀ x f, immaterial x → ¬ subjectOf x f) := by
  have h := two_immaterial_forms_can_differ_as_subjects_of_accidents_when_only_one_is_pure_actuality Person Kind god soul power immaterial pure receptive subjectOf forms divine purity reception property
  exact ⟨h.1,fun e => h.1.1 (e ▸ property),h.2⟩

/-- ST I. 77.1, ad 7 Recognizing a substantial difference. -/
theorem a_power_can_identify_an_unobserved_specific_difference_without_being_what_constitutes_that_difference
    (Person Kind : Type)
    (reason rationalForm : Kind)
    (bears : Person → Kind → Prop)
    (constitutes : Kind → Prop)
    (recognition : ∀ p, bears p reason ↔ bears p rationalForm)
    (roles : constitutes rationalForm ∧ ¬ constitutes reason)
    : (∀ p, bears p reason ↔ bears p rationalForm) ∧ reason ≠ rationalForm ∧ ¬ (∀ x y, (∀ p, bears p x ↔ bears p y) → (constitutes x ↔ constitutes y)) := by
  exact ⟨recognition,fun e => roles.2 (e ▸ roles.1),fun all => roles.2 ((all _ _ recognition).2 roles.1)⟩

/-- ST I. 77.1, ad 1 Reading across Augustine’s two triads. -/
theorem the_three_relative_names_can_be_distinguished_under_the_same_essential_description_of_the_one_mind
    (Person Kind : Type)
    (memory intellect will : Person)
    (mind : Kind)
    (bearer role : Person → Kind)
    (one : bearer memory = mind)
    (two : bearer intellect = mind)
    (three : bearer will = mind)
    (mi : role memory ≠ role intellect)
    (mw : role memory ≠ role will)
    (iw : role intellect ≠ role will)
    : (bearer memory = bearer intellect ∧ bearer intellect = bearer will) ∧ (memory ≠ intellect ∧ memory ≠ will ∧ intellect ≠ will) ∧ ¬ (∀ x y, bearer x = bearer y → x = y) := by
  have h := Lombard.three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills memory intellect will mind bearer role one two three mi mw iw
  exact ⟨h.1,h.2.1,fun all => h.2.1.1 (all _ _ h.1.1)⟩

/-- ST I. 77.1, ad 5 The range of knowledge, the range of love and the bearer of a color. -/
theorem extending_one_act_to_several_objects_does_not_transfer_a_particular_color_from_its_bearer_to_those_objects
    (Person Kind : Type)
    (self other : Person)
    (color love knowledge : Kind)
    (inheres reaches : Kind → Person → Prop)
    (distinct : self ≠ other)
    (particular : inheres color self)
    (oneBearer : ∀ x y, inheres color x → inheres color y → x = y)
    (selfLoved : reaches love self)
    (anotherLoved : reaches love other)
    (selfKnown : reaches knowledge self)
    (anotherKnown : reaches knowledge other)
    : (reaches love other ∧ reaches knowledge other ∧ ¬ inheres color other) ∧ ¬ (∀ x, reaches love x → inheres color x) ∧ ¬ (∀ x, reaches knowledge x → inheres color x) := by
  have h := Lombard.the_capacity_to_know_or_love_another_extends_beyond_the_bearer_in_a_different_sense_from_a_colour_belonging_to_two_bodies self other color love knowledge inheres reaches distinct particular oneBearer selfLoved anotherLoved selfKnown anotherKnown
  exact ⟨⟨anotherLoved,anotherKnown,h.1.2⟩,fun all => h.1.2 (all _ anotherLoved),fun all => h.1.2 (all _ anotherKnown)⟩

end Aquinas.Prima
