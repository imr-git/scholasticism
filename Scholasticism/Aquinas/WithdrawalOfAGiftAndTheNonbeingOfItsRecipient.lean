import Scholasticism.Aquinas.SaltTheFirstMotionAndTheCausesOfPersistence

namespace Aquinas.Prima

/-- ST I. 104.3, arg. 1 Augustine on a cause of defect. -/
theorem augustines_exclusion_of_god_as_positive_cause_of_defection_requires_a_further_identification_to_exclude_withdrawal
    (Case : Type)
    (stops decaysFromPositiveAct : Case → Prop)
    (augustine : ∀ s, ¬ decaysFromPositiveAct s)
    (transfer : ∀ s, stops s → decaysFromPositiveAct s)
    : ¬ (∃ s, stops s) := by
  exact fun ⟨s,h⟩ => augustine _ (transfer _ h)

/-- ST I. 104.3, arg. 2 Divine goodness and the existence of this creature. -/
theorem gods_unfailing_goodness_does_not_by_itself_make_each_creatures_existence_a_necessary_consequence
    (Order : Type)
    (given withheld : Order)
    (godGood creatureExists : Order → Prop)
    (goodness : ∀ sc, godGood sc)
    (donation : creatureExists given)
    (freedom : ¬ creatureExists withheld)
    : (godGood given ∧ creatureExists given) ∧ (godGood withheld ∧ ¬ creatureExists withheld) ∧ ¬ (∀ sc, godGood sc → creatureExists sc) := by
  exact ⟨⟨goodness _,donation⟩,⟨goodness _,freedom⟩,fun all => freedom (all _ (goodness _))⟩

/-- ST I. 104.3, arg. 3 The term of an action. -/
theorem corruption_with_a_positive_generated_term_does_not_exhibit_a_change_whose_product_is_nothing
    (Act Effect : Type)
    (corruption : Act)
    (newForm : Effect)
    (produced : Act → Effect → Prop)
    (acting : Act → Prop)
    (change : acting corruption ∧ produced corruption newForm)
    (target : ∀ a, acting a → (∃ e, produced a e))
    : (∃ e, produced corruption e) ∧ ¬ (∃ a, acting a ∧ ¬ (∃ e, produced a e)) := by
  exact ⟨⟨newForm,change.2⟩,fun ⟨a,act,n⟩ => n (target _ act)⟩

/-- ST I. 104.3, s. c. Jeremiah’s petition and the Greek wording. -/
theorem a_prayer_against_being_reduced_to_nothing_and_a_prayer_against_being_made_few_differ_in_what_the_words_alone_support
    (before after : Nat)
    (someRemain : 0 < after)
    (fewer : after < before)
    : (after < before ∧ after ≠ 0) ∧ ¬ (∀ n: Nat, n < before → n = 0) := by
  have n := Nat.ne_of_gt someRemain
  exact ⟨⟨fewer,n⟩,fun all => n (all _ fewer)⟩

/-- ST I. 104.3, s. c. Jerome on correction in judgment. -/
theorem jeromes_reading_of_the_petition_as_paternal_correction_retains_a_subject_capable_of_amendment
    (Being : Type)
    (petitioner : Being)
    (chastened stillExists amended : Being → Prop)
    (discipline : chastened petitioner)
    (fruit : ∀ x, chastened x → amended x)
    (subject : ∀ x, amended x → stillExists x)
    : (amended petitioner ∧ stillExists petitioner) ∧ ¬ (∀ x, chastened x → ¬ stillExists x) := by
  have m := fruit _ discipline
  exact ⟨⟨m,subject _ m⟩,fun h => h _ discipline (subject _ m)⟩

/-- ST I. 104.3, co. The premise about willing. -/
theorem a_naturally_invariant_production_and_a_freely_selected_created_effect_give_different_answers_to_the_power_to_withhold
    (Good : Type)
    (divine created : Good)
    (willed necessary freeChoice : Good → Prop)
    (endRule : necessary divine)
    (other : ∀ x, x ≠ divine → willed x → ¬ necessary x)
    (criterion : ∀ x, willed x → ¬ necessary x → freeChoice x)
    (actual : willed created ∧ created ≠ divine)
    : (necessary divine ∧ freeChoice created) ∧ ¬ necessary created := by
  have h := the_divine_goodness_is_necessary_as_an_end_while_an_act_concerning_a_created_good_can_be_free Good divine created willed necessary freeChoice endRule other criterion actual
  exact ⟨h,other _ actual.2 actual.1⟩

/-- ST I. 104.3, co. From the free gift to its cessation. -/
theorem the_power_to_withhold_continued_being_and_the_dependence_of_an_existing_creature_jointly_support_the_conditional_of_annihilation
    (Thing : Type)
    (creature : Thing)
    (existsNow sustained canWithdraw : Thing → Prop)
    (present : existsNow creature)
    (dependence : ∀ x, existsNow x → sustained x)
    (possible : canWithdraw creature)
    : (canWithdraw creature ∧ (¬ sustained creature → ¬ existsNow creature)) ∧ (existsNow creature ∧ sustained creature) := by
  have h := withdrawal_of_the_gift_of_being_would_leave_no_subsisting_effect Thing creature existsNow sustained canWithdraw dependence possible
  exact ⟨h,present,dependence _ present⟩

/-- ST I. 104.3, ad 1 Per se and incidental causation. -/
theorem the_absence_of_a_required_giving_act_suffices_for_the_effects_absence_without_producing_nonbeing_as_a_positive_term
    (Case : Type)
    (withheld : Case)
    (existsAt activity producedNothing : Case → Prop)
    (required : ∀ c, existsAt c → activity c)
    (quiet : ¬ activity withheld)
    (action : ∀ c, producedNothing c → activity c)
    : ¬ existsAt withheld ∧ ¬ producedNothing withheld := by
  exact ⟨fun e => quiet (required _ e),fun p => quiet (action _ p)⟩

/-- ST I. 104.3, ad 2 The direction of dependence. -/
theorem created_goods_can_depend_on_divine_goodness_while_divine_goodness_has_no_reciprocal_dependence_on_their_existence
    (Order : Type)
    (made withheld : Order)
    (goodness : Order → Nat)
    (creatureExists : Order → Prop)
    (constantGood : goodness made = goodness withheld)
    (existsMade : creatureExists made)
    (absent : ¬ creatureExists withheld)
    : (goodness made = goodness withheld ∧ made ≠ withheld) ∧ ¬ (∀ a b, goodness a = goodness b → (creatureExists a ↔ creatureExists b)) := by
  exact ⟨⟨constantGood,fun e => absent (e ▸ existsMade)⟩,fun all => absent ((all _ _ constantGood).1 existsMade)⟩

/-- ST I. 104.3, ad 3 What would be done in annihilation?. -/
theorem cessation_of_the_required_activity_differs_from_an_action_having_nothing_as_its_generated_effect
    (Case Term : Type)
    (withdrawn : Case)
    (existsAt sustaining active : Case → Prop)
    (product : Case → Term → Prop)
    (dependence : ∀ c, existsAt c → sustaining c)
    (stops : ¬ sustaining withdrawn)
    (act : ∀ c, active c → (∃ t, product c t))
    : ¬ existsAt withdrawn ∧ ¬ (∃ c, active c ∧ ¬ (∃ t, product c t)) := by
  exact ⟨fun e => stops (dependence _ e),fun ⟨c,a,n⟩ => n (act _ a)⟩

end Aquinas.Prima
