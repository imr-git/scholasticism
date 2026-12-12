import Scholasticism.Aquinas.Perfection
import Scholasticism.Aquinas.TheFourWoundsAndAugustinesTwoPenalConditions

namespace Aquinas.MeasureFormAndOrderAtFourLevelsOfGood

/-- I-II.85.4, arg. 1. Augustine associates the absence of every component with the absence of good. The argument excludes total destruction of the natural good in which the fault inheres. -/
theorem a_surviving_natural_good_excludes_the_complete_absence_of_measure_form_and_order_at_the_level_of_that_good
    {G : Type}
    (nature : G)
    (good mode form order : G → Prop)
    (present : good nature)
    (absence : ∀ g, (¬ mode g ∧ ¬ form g ∧ ¬ order g) → ¬ good g) :
    ¬ (¬ mode nature ∧ ¬ form nature ∧ ¬ order nature) := fun h => absence _ h present

/-- I-II.85.4, arg. 2. The objection identifies the fault with the privation constituting the fault. Causality must be distinguished from this constitutive description. -/
theorem an_act_cannot_cause_the_very_privation_that_constitutes_it_by_a_strict_priority_to_itself
    {E : Type}
    (fault privation : E)
    (causes : E → E → Prop)
    (same : fault = privation)
    (irreflexive : ∀ e, ¬ causes e e) :
    ¬ causes fault privation := fun h => irreflexive _ (same ▸ h)

/-- I-II.85.4, arg. 3. The objection infers distinct causes from distinct privations. The exclusivity premise is exposed so that the reply can test it. -/
theorem different_effects_require_different_faults_only_under_the_extra_assumption_that_each_fault_has_at_most_one_effect
    {F E : Type}
    (act : F)
    (lostMeasure lostForm : E)
    (causes : F → E → Prop)
    (first : causes act lostMeasure)
    (distinct : lostMeasure ≠ lostForm)
    (unique : ∀ f x y, causes f x → causes f y → x = y) :
    ¬ causes act lostForm := fun h => distinct (unique _ _ _ first h)

/-- I-II.85.4, ad 3. Aquinas makes the three co-varying descriptions depend on the form. One loss is therefore sufficient for the linked privations under the stated condition. -/
theorem the_dependency_of_measure_and_order_on_form_allows_the_three_defects_to_accompany_the_same_loss
    {G : Type}
    (act : G)
    (measure form order : G → Prop)
    (central : ¬ form act)
    (accompanied : ∀ g, measure g → form g)
    (consequent : ∀ g, order g → form g) :
    ¬ measure act ∧ ¬ form act ∧ ¬ order act := ⟨fun m => central (accompanied _ m),central,fun o => central (consequent _ o)⟩

/-- I-II.85.4, s. c.. Psalm 6 asks for healing in weakness. An analogy from illness to fault also needs a premise specifying what due good is affected in each case. -/
theorem the_psalmic_analogy_needs_a_correspondence_between_bodily_integrity_and_the_souls_due_order_to_yield_a_triple_privation
    {S : Type}
    (body soul : S)
    (weakened losesMeasure losesForm losesOrder : S → Prop)
    (psalm : weakened body)
    (analogy : weakened body → weakened soul)
    (injury : ∀ s, weakened s → losesMeasure s ∧ losesForm s ∧ losesOrder s) :
    (losesMeasure body ∧ losesForm body ∧ losesOrder body) ∧ (losesMeasure soul ∧ losesForm soul ∧ losesOrder soul) := ⟨injury _ psalm,injury _ (analogy psalm)⟩

/-- I-II.85.4, co.. The Prima derives the three aspects from the form of a created good. Applying the result to the substantive bearer leaves room for the characteristic privation at the level of the act and avoids making the act its own cause. -/
theorem measure_form_and_order_can_remain_in_a_created_subject_while_the_due_order_of_its_particular_act_is_absent
    {G : Type}
    (nature act : G)
    (good complete form measure order : G → Prop)
    (substance : good nature)
    (perfection : ∀ g, good g → complete g)
    (integrity : ∀ g, complete g → form g)
    (requisites : ∀ g, form g → measure g)
    (consequence : ∀ g, form g → order g)
    (fault : ¬ order act) :
    (measure nature ∧ form nature ∧ order nature) ∧ ¬ order act ∧ nature ≠ act := by
  have r := Aquinas.Prima.mode_species_and_order G good complete form measure order perfection integrity requisites consequence nature substance
  exact ⟨r,fault,fun eq => fault (eq ▸ r.2.2)⟩

end Aquinas.MeasureFormAndOrderAtFourLevelsOfGood
