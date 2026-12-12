import Scholasticism.Aquinas.CharityAsFriendship

namespace Aquinas.CharityAndGrowth

/-- II-II.24.1, co.. Aquinas excludes the sensible appetite as subject by applying its limited range to the divine good loved in charity. -/
theorem the_range_of_charity_places_it_in_intellectual_appetite
    {P G : Type}
    (reaches : P → G → Prop)
    (sensible : G → Prop)
    (sensory : P)
    (divine : G)
    (rangeOfSense : ∀ g, reaches sensory g → sensible g)
    (exceedsSense : ¬ sensible divine) :
    ¬ reaches sensory divine := fun h => exceedsSense (rangeOfSense divine h)

/-- II-II.24.2, co.. Since the natural effect of a cause cannot surpass its measure, charity’s participation in divine friendship exceeds what one can acquire by unaided natural powers. -/
theorem a_supernatural_effect_exceeds_unaided_natural_causation
    {E : Type}
    (withinNaturalMeasure producedByNature divineParticipation : E → Prop)
    (charity : E)
    (friendship : divineParticipation charity)
    (transcendence : ∀ e, divineParticipation e → ¬ withinNaturalMeasure e)
    (proportionality : ∀ e, producedByNature e → withinNaturalMeasure e) :
    ¬ producedByNature charity := fun h => transcendence charity friendship (proportionality charity h)

/-- II-II.24.3, co.. If the giver grants differently to two equally endowed recipients, the degree of charity cannot be read off from natural capacity alone. -/
theorem the_measure_of_a_gift_need_not_be_fixed_by_natural_capacity
    {A N D : Type}
    (capacity : A → N)
    (gift : A → D)
    (first second : A)
    (equalNature : capacity first = capacity second)
    (divineDistribution : gift first ≠ gift second) :
    ¬ (∀ x y, capacity x = capacity y → gift x = gift y) := fun h => divineDistribution (h first second equalNature)

/-- II-II.24.4, co.. A possible further approach to the final end exhibits a stage beyond the present degree of charity under Aquinas’s account of spiritual progress. -/
theorem growth_on_the_way_requires_an_increase_in_the_union_charity_gives
    {S : Type}
    (nearer strongerLove : S → S → Prop)
    (current : S)
    (pilgrimage : ∃ s, nearer s current)
    (union : ∀ s t, nearer s t → strongerLove s t) :
    ∃ s, strongerLove s current := by obtain ⟨s, nextStage⟩ := pilgrimage; exact ⟨s, union s current nextStage⟩

/-- II-II.24.5, co.. Addition of one charity to another would require distinct forms where the account of intensification preserves the very same form. -/
theorem one_form_can_be_more_intensely_possessed_without_a_second_form
    {S F : Type}
    (formOf : S → F)
    (addsDistinctForm : S → S → Prop)
    (earlier later : S)
    (continuity : formOf earlier = formOf later)
    (addition : ∀ x y, addsDistinctForm x y → formOf x ≠ formOf y) :
    ¬ addsDistinctForm earlier later := fun h => addition earlier later h continuity

/-- II-II.24.6, co.. A charitable act can make a further act readier before it occasions a present intensification, as preparation can precede organic growth. -/
theorem disposition_to_growth_can_precede_an_actual_increase
    {A : Type}
    (prepares increasesNow : A → Prop)
    (act : A)
    (disposition : prepares act)
    (interval : ¬ increasesNow act) :
    ¬ (∀ a, prepares a → increasesNow a) := fun h => interval (h act disposition)

/-- II-II.24.7, co. If every attained degree admits increase, then no attained degree is a greatest one, formalizing the article’s conclusion without an actual infinite degree. -/
theorem the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree
    {D : Type} (attained : D → Prop) (greater : D → D → Prop)
    (growth : ∀ d, attained d → ∃ e, attained e ∧ greater e d) :
    ¬ ∃ d, attained d ∧ ∀ e, attained e → ¬ greater e d := by
  rintro ⟨d, atDegree, lastDegree⟩
  obtain ⟨e, advanced, further⟩ := growth d atDegree
  exact lastDegree e advanced further

/-- II-II.24.8, co.. The perfection measured by all the lovableness of the divine object requires a measure that no finite creature’s act can have. -/
theorem finite_love_cannot_exhaust_an_infinitely_lovable_object
    {A : Type}
    (finite infiniteMeasure exhaustsLovability : A → Prop)
    (act : A)
    (creature : finite act)
    (finitude : ∀ a, finite a → ¬ infiniteMeasure a)
    (divineGoodness : ∀ a, exhaustsLovability a → infiniteMeasure a) :
    ¬ exhaustsLovability act := fun h => finitude act creature (divineGoodness act h)

/-- II-II.24.9, co.. The passage contrasts the novice’s principal care to avoid falling and the advanced person’s principal care to cleave to God, amid many intermediate degrees. -/
theorem distinct_principal_concerns_mark_stages_of_charity
    {S C : Type}
    (chiefCare : S → C)
    (beginner mature : S)
    (avoidingFall cleaving : C)
    (firstCare : chiefCare beginner = avoidingFall)
    (matureCare : chiefCare mature = cleaving)
    (offices : avoidingFall ≠ cleaving) :
    beginner ≠ mature := fun h => offices (firstCare.symm.trans ((congrArg chiefCare h).trans matureCare))

/-- II-II.24.10, co.. A defect concerning the means can dispose one to a future loss while leaving in place one’s present orientation to the final good. -/
theorem being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease
    {A : Type}
    (disposesToLoss withdrawsFromEnd : A → Prop)
    (venial : A)
    (disposition : disposesToLoss venial)
    (orderOfEnd : ¬ withdrawsFromEnd venial) :
    ¬ (∀ a, disposesToLoss a → withdrawsFromEnd a) := fun h => orderOfEnd (h venial disposition)

/-- II-II.24.11, co.. The stability Aquinas attributes to charity in beatitude follows from vision of goodness itself precluding the contrary appearance that defection would require. -/
theorem vision_of_goodness_excludes_the_misjudgment_presupposed_by_defection
    {A : Type}
    (seesGoodness contrarySeemsGood defects : A → Prop)
    (blessed : A)
    (vision : seesGoodness blessed)
    (appearance : ∀ x, seesGoodness x → ¬ contrarySeemsGood x)
    (defection : ∀ x, defects x → contrarySeemsGood x) :
    ¬ defects blessed := fun h => appearance blessed vision (defection blessed h)

/-- II-II.24.12, co.. A single choice placing a contrary end above God conflicts with the order of love constitutive of charity. -/
theorem preferring_a_contrary_end_is_incompatible_with_supreme_friendship
    {A G : Type}
    (prefers : A → G → G → Prop)
    (inCharity : A → Prop)
    (agent : A)
    (contrary god : G)
    (choice : prefers agent contrary god)
    (supremeLove : ∀ a g, inCharity a → ¬ prefers a g god) :
    ¬ inCharity agent := fun h => supremeLove agent contrary h choice

end Aquinas.CharityAndGrowth
