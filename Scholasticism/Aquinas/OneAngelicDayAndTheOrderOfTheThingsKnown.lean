import Scholasticism.Aquinas.PairsOfDaysAndTheProperDivisorsOfSix
import Scholasticism.Lombard.KnowledgeAndAuthorshipArguments

namespace Aquinas.Prima

/-- ST I. 74.2, arg. 1 The day on which heaven and shrub were made. -/
theorem the_summary_in_genesis_two_identifies_first_and_third_days_only_if_its_day_is_the_identical_temporal_interval_used_in_both_clauses
    (Kind : Type)
    (first third summary : Kind)
    (heaven shrub : Nat)
    (dated : Nat → Kind)
    (early : dated heaven = first)
    (plant : dated shrub = third)
    (common : dated heaven = summary ∧ dated shrub = summary)
    : first = third ∧ dated heaven = dated shrub := by
  have e := common.1.trans common.2.symm
  exact ⟨early.symm.trans (e.trans plant),e⟩

/-- ST I. 74.2, arg. 2 The word together in Sirach. -/
theorem creation_together_rules_out_temporally_separate_makings_if_simultaneity_governs_the_dates_of_the_completed_works
    (Kind : Type)
    (sky land : Kind)
    (t : Nat)
    (timeMade : Kind → Nat)
    (created : Kind → Prop)
    (works : created sky ∧ created land)
    (together : ∀ x, created x → timeMade x = t)
    : timeMade sky = timeMade land ∧ (timeMade sky ≠ timeMade land → ¬ (∀ x, created x → timeMade x = t)) := by
  have e := (together _ works.1).trans (together _ works.2).symm
  exact ⟨e,fun n all => n ((all _ works.1).trans (all _ works.2).symm)⟩

/-- ST I. 74.2, arg. 3 An apparently uncreated seventh day. -/
theorem identifying_a_new_daily_occurrence_with_a_new_kind_would_exclude_the_created_seventh_day
    (Kind : Type)
    (day : Kind)
    (later madeByGod newlyInstituted : Kind → Prop)
    (distinctDay : later day)
    (cessation : ¬ newlyInstituted day)
    (inference : ∀ d, later d → madeByGod d → newlyInstituted d)
    : ¬ madeByGod day ∧ (madeByGod day → ¬ (∀ d, later d → madeByGod d → newlyInstituted d)) := by
  exact ⟨fun h => cessation (inference _ distinctDay h),fun h all => cessation (all _ distinctDay h)⟩

/-- ST I. 74.2, arg. 4 The objection from an unused interval. -/
theorem instantaneous_execution_of_each_command_excludes_a_later_day_only_if_every_intervening_interval_is_purposeless
    (firstEnd nextStart : Nat)
    (needless : Prop)
    (later : firstEnd < nextStart)
    (exclusion : ¬ needless)
    : ¬ (firstEnd < nextStart → needless) ∧ firstEnd ≠ nextStart := by
  exact ⟨fun h => exclusion (h later),Nat.ne_of_lt later⟩

/-- ST I. 74.2, s. c. Ordinal words and their subjects. -/
theorem the_ordinals_second_and_third_require_distinct_items_in_the_order_that_is_counted
    (Kind : Type)
    (second third : Kind)
    (order : Kind → Nat)
    (names : order second = 2 ∧ order third = 3)
    : second ≠ third ∧ order second < order third := by
  have h : order second < order third := by omega
  exact ⟨fun e => (Nat.ne_of_lt h) (congrArg order e),h⟩

/-- ST I. 74.2, co. One day presented sevenfold. -/
theorem one_angelic_day_can_know_works_that_differ_in_natural_order_without_successive_acts_of_knowing
    (Kind : Type)
    (light plants : Kind)
    (oneDay : Nat)
    (knownIn rank : Kind → Nat)
    (lightKnown : knownIn light = oneDay)
    (plantsKnown : knownIn plants = oneDay)
    (ordered : rank light < rank plants)
    : (knownIn light = knownIn plants ∧ light ≠ plants) ∧ ¬ (∀ x y, rank x < rank y → knownIn x < knownIn y) := by
  have h := distinct_works_can_be_known_in_one_angelic_day Kind Nat light plants oneDay knownIn rank lightKnown plantsKnown (Nat.ne_of_lt ordered)
  exact ⟨h,fun all => (Nat.ne_of_lt (all _ _ ordered)) h.1⟩

/-- ST I. 74.2, co. The dialogue attributed to Augustine. -/
theorem the_earth_known_in_living_wisdom_and_the_same_earth_known_in_itself_need_not_be_living_in_its_own_nature
    (Kind : Type)
    (earth : Kind)
    (made inWisdom lifeItself livesByNature : Kind → Prop)
    (creation : made earth)
    (sapiential : ∀ x, made x → inWisdom x)
    (stronger : ∀ x, lifeItself x → livesByNature x)
    (inanimate : ¬ livesByNature earth)
    : (inWisdom earth ∧ ¬ lifeItself earth ∧ ¬ livesByNature earth) ∧ ¬ (∀ x, made x ∧ inWisdom x → lifeItself x) := by
  have h := Lombard.augustines_earth_example_excludes_attaching_life_to_every_created_thing_in_its_own_nature earth made inWisdom lifeItself livesByNature creation sapiential stronger inanimate
  exact ⟨⟨h.1.2.1,h.1.2.2,inanimate⟩,h.2⟩

/-- ST I. 74.2, co. Where the two accounts still differ. -/
theorem agreement_about_the_initial_elements_and_the_absence_of_actual_animals_leaves_open_four_temporal_intervals
    (Kind : Type)
    (successive simultaneous : Kind)
    (formedElements actualLife needsFourIntervals : Kind → Prop)
    (common : formedElements successive ∧ formedElements simultaneous ∧ ¬ actualLife successive ∧ ¬ actualLife simultaneous)
    (one : needsFourIntervals successive)
    (other : ¬ needsFourIntervals simultaneous)
    : (successive ≠ simultaneous ∧ formedElements simultaneous ∧ ¬ actualLife successive) ∧ ¬ (∀ r, formedElements r → ¬ actualLife r → needsFourIntervals r) := by
  exact ⟨⟨fun e => other (e ▸ one),common.2.1,common.2.2.1⟩,fun all => other (all _ common.2.1 common.2.2.2)⟩

/-- ST I. 74.2, co. The order of an exposition. -/
theorem a_preference_for_explaining_the_successive_reading_first_does_not_rule_out_simultaneous_making_on_the_other_reading
    (Person Kind : Type)
    (one two : Person)
    (told made : Person → Nat)
    (successive simultaneous : Kind)
    (favoured received firstToTeach compatible : Kind → Prop)
    (ordered : told one ≠ told two)
    (together : made one = made two)
    (letter : favoured successive)
    (commonReading : received successive)
    (method : ∀ r, favoured r → received r → firstToTeach r)
    (alternative : compatible simultaneous)
    (distinct : successive ≠ simultaneous)
    : firstToTeach successive ∧ (∃ r, compatible r ∧ r ≠ successive) ∧ ¬ (∀ x y, told x ≠ told y → made x ≠ made y) := by
  exact Lombard.preferring_the_six_day_reading_for_exposition_does_not_make_order_of_speech_decisive_for_time_of_creation one two told made successive simultaneous favoured received firstToTeach compatible ordered together letter commonReading method alternative distinct

/-- ST I. 74.2, ad 1 Before it sprang up. -/
theorem the_day_assigned_to_a_shrub_in_power_does_not_fix_the_day_of_its_actual_sprouting
    (Kind : Type)
    (initial later : Kind)
    (power actual : Kind → Prop)
    (origin : power initial)
    (prior : ¬ actual initial)
    (sprouting : actual later)
    : (power initial ∧ ¬ actual initial ∧ actual later) ∧ initial ≠ later := by
  have h := the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage Kind initial later power actual origin prior sprouting
  exact ⟨⟨origin,prior,h.2⟩,h.1.1⟩

/-- ST I. 74.2, ad 2 The scope of created together. -/
theorem the_simultaneous_creation_of_two_substances_does_not_force_their_later_distinction_and_adornment_to_occur_simultaneously
    (Kind : Type)
    (water earth : Kind)
    (created formed : Kind → Nat)
    (substance : created water = created earth)
    (distinction : formed water < formed earth)
    : (created water = created earth ∧ formed water ≠ formed earth) ∧ ¬ (∀ x y, created x = created y → formed x = formed y) := by
  have n := Nat.ne_of_lt distinction
  exact ⟨⟨substance,n⟩,fun all => n (all _ _ substance)⟩

/-- ST I. 74.2, ad 3 An existing order can have another occurrence. -/
theorem the_succession_of_a_later_day_is_compatible_with_no_new_kind_of_day_being_instituted
    (Kind : Type)
    (first seventh : Kind)
    (number kind : Kind → Nat)
    (dates : number first < number seventh)
    (recurring : kind first = kind seventh)
    : (first ≠ seventh ∧ kind first = kind seventh) ∧ ¬ (∀ x y, number x ≠ number y → kind x ≠ kind y) := by
  have n := Nat.ne_of_lt dates
  exact ⟨⟨fun e => n (congrArg number e),recurring⟩,fun all => all _ _ n recurring⟩

/-- ST I. 74.2, ad 4 Distinct states and divine power. -/
theorem an_intentionally_ordered_sequence_of_effects_does_not_infer_an_inability_to_produce_them_together
    (Kind : Type)
    (single successive : Kind)
    (possible actual : Kind → Prop)
    (could : possible single)
    (chosen : actual successive)
    (different : single ≠ successive)
    (oneHistory : ∀ x y, actual x → actual y → x = y)
    : (possible single ∧ ¬ actual single) ∧ ¬ (∀ h, possible h → actual h) := by
  have n := fun a => different (oneHistory _ _ a chosen)
  exact ⟨⟨could,n⟩,fun all => n (all _ could)⟩

/-- ST I. 74.2, ad 5 The response to the ordinal argument. -/
theorem the_second_and_third_works_can_have_different_natural_ranks_in_a_single_moment_of_knowledge
    (Kind : Type)
    (second third : Kind)
    (oneDay : Nat)
    (knownIn rank : Kind → Nat)
    (sameDay : knownIn second = oneDay ∧ knownIn third = oneDay)
    (ordinals : rank second = 2 ∧ rank third = 3)
    : (rank second < rank third ∧ knownIn second = knownIn third) ∧ second ≠ third := by
  have before : rank second < rank third := by omega
  have h := one_angelic_day_can_know_works_that_differ_in_natural_order_without_successive_acts_of_knowing Kind second third oneDay knownIn rank sameDay.1 sameDay.2 before
  exact ⟨⟨before,h.1.1⟩,h.1.2⟩

end Aquinas.Prima
