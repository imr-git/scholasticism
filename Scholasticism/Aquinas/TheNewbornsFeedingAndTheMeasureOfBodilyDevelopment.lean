import Scholasticism.Aquinas.TwoReadingsOfTheGardenBlessingAndTheRuleOfBodilyPleasure

namespace Aquinas.Prima

/-- ST I. 99.1, arg. 1 The direction of Augustine’s comparison. -/
theorem a_fit_between_present_mental_and_bodily_weakness_does_not_alone_license_the_converse_in_the_innocent_state
    (State : Type)
    (present innocent : State)
    (mentallyWeak lacksAdultStrength : State → Prop)
    (actual : mentallyWeak present ∧ lacksAdultStrength present)
    (younger : ¬ mentallyWeak innocent ∧ lacksAdultStrength innocent)
    : (mentallyWeak present ∧ lacksAdultStrength present) ∧ ¬ (∀ s, lacksAdultStrength s → mentallyWeak s) := by
  exact ⟨actual,fun h => younger.1 (h _ younger.2)⟩

/-- ST I. 99.1, arg. 2 What the newborn animal shows. -/
theorem smallness_can_coexist_with_immediate_walking_in_some_animals_while_a_higher_rank_does_not_preserve_that_timetable
    (Animal : Type)
    (young higher : Animal)
    (small walks : Animal → Prop)
    (rank : Animal → Nat)
    (size : small young)
    (motion : walks young)
    (order : rank young < rank higher)
    (later : ¬ walks higher)
    : ¬ (∀ x, small x → ¬ walks x) ∧ ¬ (∀ x y, rank x < rank y → walks x → walks y) := by
  have h := Lombard.small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone young small walks size motion
  exact ⟨h.2,fun all => later (all _ _ order motion)⟩

/-- ST I. 99.1, arg. 3 A frustrated desire. -/
theorem the_absence_of_distress_would_require_access_to_every_act_only_if_every_unavailable_act_were_actually_desired
    (Act : Type)
    (later : Act)
    (desired available : Act → Prop)
    (scope : ∀ x, desired x → available x)
    (growth : ¬ available later)
    : ¬ desired later ∧ ¬ (∀ x, available x) := by
  exact ⟨fun d => growth (scope _ d),fun all => growth (all _)⟩

/-- ST I. 99.1, arg. 4 Two quantitative comparisons. -/
theorem the_absence_of_decline_from_adult_strength_leaves_open_an_initial_increase_toward_it
    (infant mature later : Nat)
    (develops : infant < mature)
    (maintained : later = mature)
    : infant < later ∧ ¬ (later < mature) := by omega

/-- ST I. 99.1, s. c. The order of coming to be. -/
theorem a_generated_child_can_begin_with_less_power_than_it_will_have_at_its_perfection
    (Stage : Type)
    (birth maturity : Stage)
    (strength : Stage → Nat)
    (development : strength birth < strength maturity)
    : birth ≠ maturity ∧ ¬ (strength maturity ≤ strength birth) := by
  exact ⟨fun h => by subst birth; exact Nat.lt_irrefl _ development,Nat.not_le_of_gt development⟩

/-- ST I. 99.1, co. The range of the revealed premise. -/
theorem bodily_obedience_yields_the_movements_due_to_infant_life_without_yielding_the_movements_of_every_age
    (Act : Type)
    (feeding adultTask : Act)
    (fitting ordered feasible : Act → Prop)
    (sustenance : fitting feeding)
    (willing : ∀ x, fitting x → ordered x)
    (rectitude : ∀ x, ordered x → feasible x)
    (laterTask : ¬ feasible adultTask)
    : (feasible feeding ∧ ¬ feasible adultTask) ∧ feeding ≠ adultTask ∧ ¬ (∀ x, feasible x) := by
  have h := Lombard.an_age_appropriate_action_can_be_available_to_a_newborn_without_unrestricted_use_of_its_limbs feeding adultTask fitting ordered feasible sustenance willing rectitude laterTask
  exact ⟨h.1,fun eq => laterTask (eq ▸ h.1.1),fun all => laterTask (all _)⟩

/-- ST I. 99.1, co. Lombard’s reserve and Aquinas’s determination. -/
theorem three_hypotheses_about_early_growth_remain_distinct_even_after_the_inference_from_smallness_to_universal_incapacity_has_failed
    (Course Animal : Type)
    (rapid smallActive gradual : Course)
    (young : Animal)
    (small uses : Animal → Prop)
    (adultSoon functionalSoon : Course → Prop)
    (size : small young)
    (motion : uses young)
    (first : adultSoon rapid ∧ functionalSoon rapid)
    (second : ¬ adultSoon smallActive ∧ functionalSoon smallActive)
    (third : ¬ adultSoon gradual ∧ ¬ functionalSoon gradual)
    : (rapid ≠ smallActive ∧ smallActive ≠ gradual ∧ rapid ≠ gradual) ∧ ¬ (∀ x, small x → ¬ uses x) := by
  have h := Lombard.smallness_at_birth_does_not_choose_between_immediate_function_and_later_development rapid smallActive gradual young small uses adultSoon functionalSoon size motion first second third
  exact ⟨h.1,h.2.2⟩

/-- ST I. 99.1, ad 1 A hungry child beside the breast. -/
theorem the_infants_difficulty_with_feeding_falls_within_the_range_of_infant_acts_where_aquinas_places_augustines_comparison
    (Act : Type)
    (feeding adultTask : Act)
    (infantAct blocked : Act → Prop)
    (need : infantAct feeding ∧ blocked feeding)
    (later : ¬ infantAct adultTask ∧ blocked adultTask)
    : feeding ≠ adultTask ∧ ¬ (∀ t, blocked t → infantAct t) ∧ (∃ t, infantAct t ∧ blocked t) := by
  exact ⟨fun e => later.1 (e ▸ need.1),fun h => later.1 (h _ later.2),⟨feeding,need⟩⟩

/-- ST I. 99.1, ad 2 Task difficulty and relative nobility. -/
theorem the_power_needed_for_a_simple_animal_act_can_be_available_even_where_a_more_demanding_act_exceeds_the_same_power
    (simple available advanced : Nat)
    (enough : simple ≤ available)
    (demanding : available < advanced)
    : simple < advanced ∧ ¬ (advanced ≤ available) := by omega

/-- ST I. 99.1, ad 3 What is desired at a given age. -/
theorem if_an_innocent_child_desires_only_fitting_acts_and_the_body_obeys_then_no_desired_act_is_blocked
    (Act : Type)
    (fitting desires canDo : Act → Prop)
    (later : Act)
    (choice : ∀ x, desires x → fitting x)
    (body : ∀ x, fitting x → canDo x)
    (grown : ¬ canDo later)
    : (∀ x, desires x → canDo x) ∧ ¬ desires later ∧ ¬ (∀ x, canDo x) := by
  have h := fun x d => body x (choice x d)
  exact ⟨h,fun d => grown (h _ d),fun all => grown (all _)⟩

/-- ST I. 99.1, ad 4 Growth and decline have different causes. -/
theorem a_limitation_following_generation_can_occur_in_the_absence_of_the_loss_that_would_follow_corruption
    (Stage : Type)
    (first : Stage)
    (generated decays immature senile : Stage → Prop)
    (history : generated first ∧ ¬ decays first)
    (growth : ∀ s, generated s → immature s)
    (loss : ∀ s, senile s → decays s)
    : (immature first ∧ ¬ senile first) ∧ ¬ (∀ s, immature s → senile s) := by
  have i := growth _ history.1
  have n := fun t => history.2 (loss _ t)
  exact ⟨⟨i,n⟩,fun all => n (all _ i)⟩

end Aquinas.Prima
