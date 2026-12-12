import Scholasticism.Aquinas.MoralVirtueSubjects

namespace Aquinas.MoralIntellectualVirtues

/-- I-II.57.1. A speculative habit enables true consideration while exercising it additionally depends on the will. -/
theorem speculative_virtue_supplies_capacity_for_truth
    {P : Type}
    (knows canConsider willsToConsider considering : P → Prop)
    (scholar : P)
    (science : knows scholar)
    (capacity : ∀ p, knows p → canConsider p)
    (use : ∀ p, considering p → willsToConsider p)
    (idle : ¬ willsToConsider scholar) :
    canConsider scholar ∧ ¬ considering scholar := ⟨capacity scholar science, fun h => idle (use scholar h)⟩

/-- I-II.57.2. The resolution of questions to highest causes makes wisdom competent for universal judgment. -/
theorem wisdom_judges_by_highest_causes
    {H : Type}
    (knowsHighest resolves judgesUniversally : H → Prop)
    (wisdom : H)
    (object : knowsHighest wisdom)
    (order : ∀ h, knowsHighest h → resolves h)
    (judgment : ∀ h, resolves h → judgesUniversally h) :
    judgesUniversally wisdom := judgment wisdom (order wisdom object)

/-- I-II.57.3. Equal excellence of the product yields the same assessment under the aspect of craftsmanship, even when two makers have different intentions. -/
theorem craft_is_assessed_by_the_work
    {P W S : Type}
    (workOf : P → W)
    (quality : W → S)
    (craftAssessment : P → S)
    (p q : P)
    (criterion : ∀ x, craftAssessment x = quality (workOf x))
    (equalWork : quality (workOf p) = quality (workOf q)) :
    craftAssessment p = craftAssessment q := (criterion p).trans (equalWork.trans (criterion q).symm)

/-- I-II.57.4. Possession of craft with a disordered will is compatible with failure of prudence. -/
theorem art_and_prudence_require_different_dispositions
    {P : Type}
    (craft rightAppetite prudent : P → Prop)
    (artisan : P)
    (art : craft artisan)
    (appetite : ¬ rightAppetite artisan)
    (ends : ∀ x, prudent x → rightAppetite x) :
    craft artisan ∧ ¬ prudent artisan := ⟨art, fun h => appetite (ends artisan h)⟩

/-- I-II.57.5. Right choice of suitable means needs practical reason in addition to the right end supplied by appetite. -/
theorem living_well_requires_prudence
    {P : Type}
    (livesWell choosesWell rightEnd rightMeans prudent : P → Prop)
    (p : P)
    (life : livesWell p)
    (election : ∀ x, livesWell x → choosesWell x)
    (elements : ∀ x, choosesWell x → rightEnd x ∧ rightMeans x)
    (reason : ∀ x, rightMeans x → prudent x) :
    rightEnd p ∧ prudent p := ⟨(elements p (election p life)).1, reason p (elements p (election p life)).2⟩

/-- I-II.57.6. Practical reason culminates in command, to which virtues of counsel and judgment are subordinate. -/
theorem counsel_and_judgment_are_ordered_to_command
    {H A : Type}
    (perfectedAct : H → A)
    (ordered : A → A → Prop)
    (subordinate : H → H → Prop)
    (counsel verdictHabit prudence : H)
    (deliberation : ordered (perfectedAct counsel) (perfectedAct prudence))
    (verdict : ordered (perfectedAct verdictHabit) (perfectedAct prudence))
    (priority : ∀ x y, ordered (perfectedAct x) (perfectedAct y) → subordinate x y) :
    subordinate counsel prudence ∧ subordinate verdictHabit prudence := ⟨priority counsel prudence deliberation, priority verdictHabit prudence verdict⟩

end Aquinas.MoralIntellectualVirtues
