import Scholasticism.Aquinas.TheExternalGoodAndTheTwoDirectionsOfAnIntellectualAct
import Scholasticism.Aquinas.MoralHatred
import Scholasticism.Aquinas.MoralCounsel

namespace Aquinas.Prima

/-- ST I. 59.3, arg. 1 Choice of something deliberated upon. -/
theorem a_universal_requirement_of_prior_inquiry_for_choice_would_block_choice_for_a_knower_with_immediate_practical_judgment
    (Kind : Type)
    (chooses inquired available : Kind → Prop)
    (freePower : Prop)
    (inquiryRule : ∀ x, chooses x → inquired x)
    (mode : ∀ x, ¬ inquired x)
    (exercise : freePower → (∃ x, available x ∧ chooses x))
    : ¬ freePower ∧ ¬ (∃ x, chooses x) := by
  have n : ¬ (∃ x, chooses x) := by rintro ⟨x,c⟩; exact mode x (inquiryRule x c)
  refine ⟨?_,n⟩
  intro h
  obtain ⟨x,_,c⟩ := exercise h
  exact n ⟨x,c⟩

/-- ST I. 59.3, arg. 2 Two alternatives in the appetite. -/
theorem certainty_about_two_natural_goods_does_not_determine_which_one_is_chosen_without_a_rule_selecting_between_them
    (Kind : Type)
    (one other : Kind)
    (goodKnown selected : Kind → Prop)
    (certain : goodKnown one ∧ goodKnown other)
    (decision : selected one ∧ ¬ selected other)
    : ¬ (∀ x y, (goodKnown x ↔ goodKnown y) → (selected x ↔ selected y)) := by
  intro byTruth
  have same : goodKnown one ↔ goodKnown other := ⟨fun _ => certain.2,fun _ => certain.1⟩
  exact decision.2 ((byTruth _ _ same).mp decision.1)

/-- ST I. 59.3, arg. 3 A power common to unequal ranks. -/
theorem unequal_grades_of_intellectual_perfection_exclude_a_common_degree_of_free_choice_only_under_a_strict_grade_transfer
    (Kind : Type)
    (lower higher : Kind)
    (understanding freedom : Kind → Nat)
    (grades : understanding lower < understanding higher)
    (ungraded : freedom lower = freedom higher)
    : ¬ (∀ x y, understanding x < understanding y → freedom x < freedom y) := by
  intro transfer
  have g := transfer _ _ grades
  omega

/-- ST I. 59.3, s. c. The inference from human dignity. -/
theorem the_comparison_of_dignities_transfers_free_judgment_if_that_perfection_is_available_in_the_higher_intellectual_mode
    (Person : Type)
    (human angel : Person)
    (dignity : Person → Nat)
    (freeJudgment discursive : Person → Prop)
    (humanCase : freeJudgment human ∧ discursive human)
    (higher : dignity human < dignity angel)
    (transfer : ∀ x y, freeJudgment x → dignity x < dignity y → freeJudgment y)
    (mode : ¬ discursive angel)
    : freeJudgment angel ∧ ¬ (∀ x, freeJudgment x → discursive x) := by
  have k := transfer _ _ humanCase.1 higher
  exact ⟨k,fun all => mode (all _ k)⟩

/-- ST I. 59.3, co. An arrow and a sheep. -/
theorem the_arrows_direction_and_the_sheeps_flight_distinguish_external_direction_from_an_animals_own_fixed_estimation
    (Person : Type)
    (arrow sheep wolf : Person)
    (isWolf judges freeInThisAction : Person → Prop)
    (threat avoids : Person → Person → Prop)
    (missile : ¬ judges arrow)
    (animal : judges sheep ∧ ¬ freeInThisAction sheep)
    (predator : isWolf wolf)
    (perception : ∀ x, isWolf x → threat sheep x)
    (reaction : ∀ x y, threat x y → avoids x y)
    : (avoids sheep wolf ∧ arrow ≠ sheep) ∧ ¬ (∀ x, judges x → freeInThisAction x) := by
  have f := Aquinas.MoralHatred.aversion_to_a_kind_without_concept_of_universality isWolf threat avoids sheep perception reaction wolf predator
  exact ⟨⟨f,fun e => missile (e.symm ▸ animal.1)⟩,fun all => animal.2 (all _ animal.1)⟩

/-- ST I. 59.3, co. The universal good and particular alternatives. -/
theorem two_distinct_options_under_the_universal_account_of_good_allow_free_practical_judgment_without_making_every_option_good
    (Person Kind : Type)
    (angel : Person)
    (forbidden : Kind)
    (intellectual freelyJudges : Person → Prop)
    (openTo : Person → Kind → Prop)
    (mind : intellectual angel)
    (alternatives : ∀ x, intellectual x → (∃ a b, a ≠ b ∧ openTo x a ∧ openTo x b))
    (choice : ∀ x a b, a ≠ b → openTo x a → openTo x b → freelyJudges x)
    (limit : ¬ openTo angel forbidden)
    : freelyJudges angel ∧ ¬ (∀ x, openTo angel x) := by
  have k := universal_judgment_allows_choice_of_particular_goods Person Kind angel intellectual freelyJudges openTo mind alternatives choice
  exact ⟨k,fun all => limit (all _)⟩

/-- ST I. 59.3, ad 1 Counsel in human choice. -/
theorem the_need_for_inquiry_in_an_uncertain_human_choice_leaves_open_choice_on_an_immediate_practical_judgment
    (Kind : Type)
    (humanCase angelCase : Kind)
    (chosen judged uncertain investigated : Kind → Prop)
    (judgment : ∀ x, chosen x → judged x)
    (inquiry : ∀ x, judged x → uncertain x → investigated x)
    (human : chosen humanCase ∧ uncertain humanCase)
    (angel : chosen angelCase ∧ ¬ investigated angelCase)
    : investigated humanCase ∧ (judged angelCase ∧ ¬ (∀ x, chosen x → investigated x)) := by
  have k := Aquinas.MoralCounsel.uncertainty_calls_for_inquiry chosen judged uncertain investigated humanCase judgment inquiry human.2 human.1
  exact ⟨k,judgment _ angel.1,fun all => angel.2 (all _ angel.1)⟩

/-- ST I. 59.3, ad 2 What the angel’s perfection depends upon. -/
theorem perfection_can_require_determination_to_the_higher_good_without_requiring_a_determinate_choice_of_every_subordinate_good
    (Kind : Type)
    (higher subordinate : Kind)
    (required determined : Kind → Prop)
    (basis : required higher)
    (perfection : ∀ g, required g → determined g)
    (openChoice : ¬ determined subordinate)
    : (determined higher ∧ ¬ required subordinate) ∧ higher ≠ subordinate := by
  have d := perfection _ basis
  exact ⟨⟨d,fun r => openChoice (perfection _ r)⟩,fun e => openChoice (e ▸ d)⟩

/-- ST I. 59.3, ad 3 Absence of coercion and excellence of choice. -/
theorem the_same_absence_of_coercion_can_accompany_unequal_excellence_in_judgment
    (Person : Type)
    (lower higher : Person)
    (coerced : Person → Prop)
    (excellence : Person → Nat)
    (freedom : ¬ coerced lower ∧ ¬ coerced higher)
    (grades : excellence lower < excellence higher)
    : (¬ coerced lower ↔ ¬ coerced higher) ∧ ¬ (∀ x y, (¬ coerced x ↔ ¬ coerced y) → excellence x = excellence y) := by
  have same : ¬ coerced lower ↔ ¬ coerced higher := ⟨fun _ => freedom.2,fun _ => freedom.1⟩
  exact ⟨same,fun uniform => (Nat.ne_of_lt grades) (uniform _ _ same)⟩

end Aquinas.Prima
