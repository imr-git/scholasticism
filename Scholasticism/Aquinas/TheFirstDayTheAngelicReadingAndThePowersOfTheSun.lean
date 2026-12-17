import Scholasticism.Aquinas.NaturalQualitiesAndThePermanenceOfIllumination
import Scholasticism.Lombard.MatterLightAndWordArguments

namespace Aquinas.Prima

/-- ST I. 67.4, arg. 1 The priority of substance. -/
theorem an_accidental_quality_cannot_be_first_absolutely_if_its_production_follows_its_substantial_bearer
    (Kind : Type)
    (bearer light : Kind)
    (rank : Kind → Nat)
    (firstAbsolutely : Kind → Prop)
    (subject : rank bearer < rank light)
    (definitionOfFirst : ∀ x, firstAbsolutely x → (∀ y, rank x ≤ rank y))
    : ¬ firstAbsolutely light ∧ bearer ≠ light := by
  exact ⟨fun h => (Nat.not_le_of_lt subject) (definitionOfFirst _ h _),fun e => (Nat.ne_of_lt subject) (congrArg rank e)⟩

/-- ST I. 67.4, arg. 2 The fourth day and the solar office. -/
theorem assigning_the_day_night_division_exclusively_to_the_fourth_day_sun_would_exclude_its_first_day_occurrence
    (startSolar : Nat)
    (dayNight : Nat → Prop)
    (fourth : startSolar = 4)
    (indispensable : ∀ d, dayNight d → startSolar ≤ d)
    : ¬ dayNight 1 := by
  intro h
  have impossible := indispensable 1 h
  omega

/-- ST I. 67.4, arg. 3 The second day and the circular course. -/
theorem the_first_days_cycle_would_require_an_already_instituted_firmament_if_every_such_cycle_were_its_exclusive_motion
    (hasCycle firmament dayNight : Nat → Prop)
    (motion : ∀ d, dayNight d → hasCycle d)
    (exclusive : ∀ d, hasCycle d → firmament d)
    (second : ¬ firmament 1)
    : ¬ hasCycle 1 ∧ ¬ dayNight 1 := by
  have n := fun h => second (exclusive _ h)
  exact ⟨n,fun h => n (motion _ h)⟩

/-- ST I. 67.4, arg. 4 When evil darkness is presumed present. -/
theorem the_original_goodness_of_the_angels_excludes_an_actual_first_day_evil_as_the_darkness_separated_from_light
    (Person : Type)
    (angel good evil : Person → Prop)
    (needsActualEvil : Prop)
    (creation : ∀ p, angel p → good p)
    (opposed : ∀ p, good p → ¬ evil p)
    (proposed : needsActualEvil → (∃ p, angel p ∧ evil p))
    : ¬ (∃ p, angel p ∧ evil p) ∧ ¬ needsActualEvil := by
  have n : ¬ (∃ p, angel p ∧ evil p) := by
    rintro ⟨p,a,e⟩
    exact opposed _ (creation _ a) e
  exact ⟨n,fun h => n (proposed h)⟩

/-- ST I. 67.4, s. c. Light as a condition of day. -/
theorem the_first_days_need_for_light_settles_its_presence_before_deciding_which_interpretation_of_the_light_is_adopted
    (Kind : Type)
    (first : Kind)
    (day present spiritual bodily : Kind → Prop)
    (counted : day first)
    (necessary : ∀ x, day x → present x)
    (readings : ∀ x, present x → spiritual x ∨ bodily x)
    : (present first ∧ (spiritual first ∨ bodily first)) ∧ (¬ present first → ¬ day first) := by
  have h := illumination_and_the_first_day Kind first day present spiritual bodily counted necessary readings
  exact ⟨h,fun n d => n (necessary _ d)⟩

/-- ST I. 67.4, co. Augustine’s account of formation. -/
theorem one_spiritual_nature_considered_in_itself_and_as_turned_to_the_word_supplies_the_two_descriptions_on_augustines_reading
    (Kind Person : Type)
    (origin conversion : Kind)
    (bearer : Kind → Person)
    (unformed adheres dark lit : Kind → Prop)
    (identity : bearer origin = bearer conversion)
    (initial : unformed origin)
    (formed : adheres conversion)
    (initialName : ∀ s, unformed s → dark s)
    (lightName : ∀ s, adheres s → lit s)
    : (dark origin ∧ lit conversion ∧ bearer origin = bearer conversion) ∧ (∃ p, bearer origin = p ∧ bearer conversion = p) := by
  have h := Lombard.the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light origin conversion bearer unformed adheres dark lit identity initial formed initialName lightName
  exact ⟨h,⟨bearer conversion,identity,rfl⟩⟩

/-- ST I. 67.4, co. Two reasons for silence about angels. -/
theorem omitting_the_angels_from_a_narrative_has_different_explanations_in_basil_and_chrysostom
    (Kind : Type)
    (basil other : Kind)
    (startsWithVisible risksIdolatry priorAngels : Kind → Prop)
    (accounts : (startsWithVisible basil ∧ priorAngels basil) ∧ (startsWithVisible other ∧ ¬ priorAngels other))
    (audience : risksIdolatry other)
    : (startsWithVisible basil ∧ priorAngels basil) ∧ (startsWithVisible other ∧ risksIdolatry other) ∧ ¬ (∀ x, startsWithVisible x → priorAngels x) := by
  exact ⟨accounts.1,⟨accounts.2.1,audience⟩,fun law => accounts.2.2 (law _ accounts.2.1)⟩

/-- ST I. 67.4, co. Order among bodily works. -/
theorem the_first_body_and_the_commoner_quality_give_distinct_reasons_for_light_to_precede_more_specific_works_of_distinction
    (Kind : Type)
    (light specific : Kind)
    (orderOfBody orderOfScope : Kind → Nat)
    (firstBody : orderOfBody light < orderOfBody specific)
    (commonFirst : orderOfScope light < orderOfScope specific)
    : (orderOfBody light < orderOfBody specific ∧ orderOfScope light < orderOfScope specific) ∧ ¬ (orderOfBody specific ≤ orderOfBody light ∨ orderOfScope specific ≤ orderOfScope light) := by
  exact ⟨⟨firstBody,commonFirst⟩,fun h => h.elim (Nat.not_le_of_lt firstBody) (Nat.not_le_of_lt commonFirst)⟩

/-- ST I. 67.4, co. Manifestation without a first-day spectator. -/
theorem the_fitting_visibility_of_each_subsequent_work_combines_with_the_first_days_need_for_light_without_postulating_a_spectator
    (Kind : Type)
    (first : Nat)
    (completedAt : Kind → Nat)
    (light observer day : Nat → Prop)
    (canSee seen : Kind → Nat → Prop)
    (ordering : ∀ w, first ≤ completedAt w)
    (persists : ∀ t, first ≤ t → light t)
    (fitness : ∀ w, light (completedAt w) → canSee w (completedAt w))
    (absent : ¬ observer first)
    (sight : ∀ w t, seen w t → observer t)
    (dayRequires : ∀ t, day t → light t)
    : (∀ w, light (completedAt w) ∧ canSee w (completedAt w)) ∧ ¬ (∃ w, seen w first) ∧ (∀ t, ¬ light t → ¬ day t) := by
  have h := Lombard.priority_of_light_for_seeing_later_works_does_not_require_an_observer_at_the_first_moment first completedAt light observer canSee seen ordering persists fitness absent sight
  exact ⟨h.1,h.2.2,fun t n d => n (dayRequires _ d)⟩

/-- ST I. 67.4, ad 1 First within the works of distinction. -/
theorem the_first_accidental_condition_of_an_already_substantially_formed_world_can_come_after_its_subject
    (Kind : Type)
    (substance light : Kind)
    (date : Kind → Nat)
    (accidental : Kind → Prop)
    (prior : date substance < date light)
    (condition : accidental light)
    (earliest : ∀ x, accidental x → date light ≤ date x)
    : (accidental light ∧ (∀ x, accidental x → date light ≤ date x)) ∧ (∃ x, date x < date light ∧ ¬ accidental x) := by
  exact ⟨⟨condition,earliest⟩,⟨substance,prior,fun h => (Nat.not_le_of_lt prior) (earliest _ h)⟩⟩

/-- ST I. 67.4, ad 2 What the present appearance cannot decide. -/
theorem the_present_invisibility_of_a_separate_primordial_light_leaves_open_alternatives_that_aquinas_tests_by_further_premises
    (Person Kind : Type)
    (light sun : Person)
    (formed : Person → Nat)
    (fromLight accompanies remadeSun separatelyVisible : Kind → Prop)
    (remade conjoined : Kind)
    (orderOfCreation : formed light < formed sun)
    (first : fromLight remade ∧ remadeSun remade)
    (second : accompanies conjoined ∧ ¬ remadeSun conjoined)
    (hidden : ¬ separatelyVisible remade ∧ ¬ separatelyVisible conjoined)
    : (light ≠ sun ∧ ¬ (∀ h, ¬ separatelyVisible h → remadeSun h)) ∧ ¬ (∀ h, ¬ separatelyVisible h → ¬ remadeSun h) := by
  have h := Lombard.the_present_invisibility_of_the_first_light_does_not_choose_between_the_two_accounts_of_its_fate light sun formed fromLight accompanies remadeSun separatelyVisible remade conjoined orderOfCreation first second hidden
  exact ⟨⟨h.1,h.2.2.2⟩,fun law => law _ hidden.1 first.2⟩

/-- ST I. 67.4, ad 2 The three cloud accounts. -/
theorem the_three_proposals_about_a_luminous_cloud_are_excluded_by_three_different_added_premises
    (vanished conjoined remade persists useful earlierForm : Prop)
    (dissipation : vanished → ¬ persists)
    (institution : persists)
    (joining : conjoined → ¬ useful)
    (purpose : useful)
    (generation : remade → earlierForm)
    (incorruptible : ¬ earlierForm)
    : ¬ (vanished ∨ conjoined ∨ remade) := by
  intro h
  rcases h with h | h | h
  · exact dissipation h institution
  · exact joining h purpose
  · exact incorruptible (generation h)

/-- ST I. 67.4, ad 2 Formless solar light. -/
theorem general_illumination_on_the_first_day_can_precede_the_particular_solar_operations_of_the_fourth_without_a_second_solar_substance
    (Kind Person : Type)
    (first fourth : Kind)
    (sunAt : Kind → Person)
    (illuminates specificPowers : Kind → Prop)
    (identity : sunAt first = sunAt fourth)
    (firstOffice : illuminates first ∧ ¬ specificPowers first)
    (fourthOffice : illuminates fourth ∧ specificPowers fourth)
    : (sunAt first = sunAt fourth ∧ first ≠ fourth) ∧ (illuminates first ∧ specificPowers fourth) ∧ ¬ (∀ t, illuminates t → specificPowers t) := by
  exact ⟨⟨identity,fun e => firstOffice.2 (e.symm ▸ fourthOffice.2)⟩,⟨firstOffice.1,fourthOffice.2⟩,fun law => firstOffice.2 (law _ firstOffice.1)⟩

/-- ST I. 67.4, ad 2 Cause, place, and time. -/
theorem the_hemispheres_and_the_times_of_day_supply_two_different_indices_for_the_separation_of_light_and_darkness
    (Person Kind : Type)
    (east west : Person)
    (dawn dusk : Kind)
    (lit : Person → Kind → Prop)
    (sunShines earthOccludes : Prop)
    (causes : sunShines ∧ earthOccludes)
    (current : lit east dawn ∧ ¬ lit west dawn)
    (later : ¬ lit east dusk)
    : (sunShines ∧ earthOccludes) ∧ east ≠ west ∧ dawn ≠ dusk := by
  exact ⟨causes,fun e => current.2 (e ▸ current.1),fun e => later (e ▸ current.1)⟩

/-- ST I. 67.4, ad 3 Expansion and contraction of the first light. -/
theorem the_absence_of_an_animal_beneficiary_and_of_a_natural_example_leave_the_alternating_emission_hypothesis_without_its_two_proposed_grounds
    (beneficiary naturalExample justifiedByUse justifiedByPattern miraculousPossible : Prop)
    (noAnimals : ¬ beneficiary)
    (noExample : ¬ naturalExample)
    (purpose : justifiedByUse → beneficiary)
    (pattern : justifiedByPattern → naturalExample)
    (divinePower : miraculousPossible)
    : (¬ justifiedByUse ∧ ¬ justifiedByPattern) ∧ miraculousPossible := by
  exact ⟨⟨fun h => noAnimals (purpose h),fun h => noExample (pattern h)⟩,divinePower⟩

/-- ST I. 67.4, ad 3 The return of the light and the later calendar. -/
theorem bedes_morning_boundary_and_the_distinction_between_daily_and_proper_motions_answer_different_questions_about_the_first_day
    (Kind : Type)
    (evening dawn completion : Kind)
    (continues extinguished daily properCalendar : Prop)
    (count : completion = dawn)
    (dividing : evening ≠ dawn)
    (test : extinguished → completion = evening)
    (alternatives : continues ∨ extinguished)
    (general : continues → daily)
    (fourthDay : ¬ properCalendar)
    : (continues ∧ ¬ extinguished) ∧ (daily ∧ ¬ properCalendar) ∧ ¬ (daily → properCalendar) := by
  have h := Lombard.bedes_argument_from_the_morning_boundary_excludes_extinction_at_the_first_evening_on_his_reading evening dawn completion continues extinguished count dividing test alternatives
  exact ⟨⟨h.1,h.2.1⟩,⟨general h.1,fourthDay⟩,fun law => fourthDay (law (general h.1))⟩

/-- ST I. 67.4, ad 4 Grace, glory, and the alternatives for darkness. -/
theorem grace_at_creation_is_consistent_with_the_foreseen_darkness_of_a_later_evil_and_with_an_initial_absence_of_glory
    (Kind : Type)
    (creation fall : Kind)
    (grace glory evil foreseen : Kind → Prop)
    (first : grace creation ∧ ¬ glory creation)
    (good : ¬ evil creation)
    (known : foreseen fall ∧ evil fall)
    : (grace creation ∧ ¬ glory creation ∧ ¬ evil creation) ∧ (foreseen fall ∧ evil fall ∧ creation ≠ fall) ∧ ¬ (∀ t, foreseen t → evil creation) := by
  exact ⟨⟨first.1,first.2,good⟩,⟨known.1,known.2,fun e => good (e.symm ▸ known.2)⟩,fun law => good (law _ known.1)⟩

end Aquinas.Prima
