import Scholasticism.Aquinas.FastingAndItsEnds

namespace Aquinas.GluttonyAndMeasure

/-- II-II.148.1, co.. The definition concerns an appetite outside due measure, distinguishing it from the natural need for nourishment. -/
theorem desire_for_food_can_be_present_without_the_disorder_named_gluttony
    {A : Type}
    (wantsFood withinMeasure gluttonous : A → Prop)
    (appetite : A)
    (hunger : wantsFood appetite)
    (fitting : withinMeasure appetite)
    (disorder : ∀ a, gluttonous a → ¬ withinMeasure a) :
    ∃ a, wantsFood a ∧ ¬ gluttonous a := ⟨appetite, hunger, fun h => disorder appetite h fitting⟩

/-- II-II.148.2, co.. An excessive desire for food need not imply willingness to violate charity for the sake of that desire. -/
theorem a_defect_in_the_use_of_means_differs_from_abandoning_the_due_end
    {A : Type}
    (exceedsMeasure abandonsDueEnd : A → Prop)
    (desire : A)
    (excess : exceedsMeasure desire)
    (orderedEnd : ¬ abandonsDueEnd desire) :
    ¬ (∀ a, exceedsMeasure a → abandonsDueEnd a) := fun h => orderedEnd (h desire excess)

/-- II-II.148.3, co.. Aquinas distinguishes comparison by object, circumstances of the agent and further effects. -/
theorem generating_further_faults_and_being_gravest_by_object_are_distinct
    {A : Type}
    (occasionsOtherFaults gravestByObject : A → Prop)
    (gluttony : A)
    (effects : occasionsOtherFaults gluttony)
    (ranking : ¬ gravestByObject gluttony) :
    ¬ (∀ a, occasionsOtherFaults a → gravestByObject a) := fun h => ranking (h gluttony effects)

/-- II-II.148.4, co.. Aquinas distinguishes food and its preparation, amount, time and manner, so excess in one dimension can occur without excess in another. -/
theorem due_quantity_does_not_secure_every_other_dimension_of_eating
    {A : Type}
    (properAmount untimely properInEveryRespect : A → Prop)
    (act : A)
    (amount : properAmount act)
    (timeDefect : untimely act)
    (condition : ∀ a, properInEveryRespect a → ¬ untimely a) :
    ¬ (∀ a, properAmount a → properInEveryRespect a) := fun h => condition act (h act amount) timeDefect

/-- II-II.148.5, co.. The appetite for pleasure helps explain the classification of gluttony as capital through final causation. -/
theorem the_attraction_of_pleasure_can_make_an_end_motivate_other_faults
    {E : Type}
    (promisesPleasure widelyDesired endOfOtherFaults : E → Prop)
    (excess : E)
    (pleasant : promisesPleasure excess)
    (attraction : ∀ e, promisesPleasure e → widelyDesired e)
    (motive : ∀ e, widelyDesired e → endOfOtherFaults e) :
    endOfOtherFaults excess := motive excess (attraction excess pleasant)

/-- II-II.148.6, co.. Aquinas gives dulling of attention as one way of connecting bodily excess to another fault. -/
theorem excessive_absorption_can_hinder_the_clarity_of_reason
    {A : Type}
    (absorbedInExcess impairsAttention impedesReason : A → Prop)
    (act : A)
    (excess : absorbedInExcess act)
    (attention : ∀ a, absorbedInExcess a → impairsAttention a)
    (reasoning : ∀ a, impairsAttention a → impedesReason a) :
    impedesReason act := reasoning act (attention act excess)

end Aquinas.GluttonyAndMeasure
