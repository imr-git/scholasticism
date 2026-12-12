import Scholasticism.Aquinas.LiberalityAndUse

namespace Aquinas.AvariceAndWealth

/-- II-II.118.1, co.. Aquinas identifies a defect when the desire for possession exceeds the measure supplied by its end. -/
theorem the_end_limits_the_acquisition_of_instrumental_goods
    {A : Type}
    (overMeasure proportionateToEnd rightlyOrdered : A → Prop)
    (acquisition : A)
    (excess : overMeasure acquisition)
    (measure : ∀ a, overMeasure a → ¬ proportionateToEnd a)
    (means : ∀ a, rightlyOrdered a → proportionateToEnd a) :
    ¬ rightlyOrdered acquisition := fun h => measure acquisition excess (means acquisition h)

/-- II-II.118.2, co.. Aquinas distinguishes the useful good of wealth from other ends that can be desired inordinately. -/
theorem avarice_in_its_strict_sense_has_a_more_specific_object_than_any_inordinate_desire
    {A : Type}
    (inordinateDesire seeksWealth strictAvarice : A → Prop)
    (ambition : A)
    (desire : inordinateDesire ambition)
    (otherEnd : ¬ seeksWealth ambition)
    (objectRule : ∀ a, strictAvarice a → seeksWealth a) :
    ∃ a, inordinateDesire a ∧ ¬ strictAvarice a := ⟨ambition, desire, fun h => otherEnd (objectRule ambition h)⟩

/-- II-II.118.3, co.. Inordinate desire opposes liberality, even in the absence of the unjust taking that separately opposes justice. -/
theorem immoderate_attachment_to_wealth_can_occur_without_taking_anothers_property
    {A : Type}
    (excessiveAttachment opposedToLiberality takesAnotherGood : A → Prop)
    (desire : A)
    (passion : excessiveAttachment desire)
    (virtue : ∀ a, excessiveAttachment a → opposedToLiberality a)
    (limit : ¬ takesAnotherGood desire) :
    ∃ a, opposedToLiberality a ∧ ¬ takesAnotherGood a := ⟨desire, virtue desire passion, limit⟩

/-- II-II.118.4, co.. Aquinas distinguishes a disordered affection subordinated to charity from a willingness to wrong God or neighbor for wealth. -/
theorem preference_for_wealth_over_charity_grounds_gravity_in_the_case_of_attachment
    {A : Type}
    (prefersWealthToCharity willingToWrong grave : A → Prop)
    (desire : A)
    (preference : prefersWealthToCharity desire)
    (choice : ∀ a, prefersWealthToCharity a → willingToWrong a)
    (severity : ∀ a, willingToWrong a → grave a) :
    grave desire := severity desire (choice desire preference)

/-- II-II.118.5, co.. Aquinas gives formal priority to the good damaged over the lowliness of the material object desired. -/
theorem lowliness_of_the_good_desired_does_not_rank_every_sin_by_gravity
    {A : Type}
    (pursuesLowerGood harmsGreaterGood : A → A → Prop)
    (avarice other : A)
    (desire : pursuesLowerGood avarice other)
    (damage : harmsGreaterGood other avarice)
    (asymmetry : ∀ a c, harmsGreaterGood a c → ¬ harmsGreaterGood c a) :
    ¬ (∀ a c, pursuesLowerGood a c → harmsGreaterGood a c) := fun h => asymmetry other avarice damage (h avarice other desire)

/-- II-II.118.6, co.. Aquinas calls avarice spiritual in the technical sense of a pleasure completed in the apprehension of possession. -/
theorem delight_in_knowing_oneself_a_possessor_is_intellectual_in_its_term
    {A : Type}
    (delightsInAwareness terminatesInApprehension spiritualPleasure : A → Prop)
    (delight : A)
    (ownership : delightsInAwareness delight)
    (cognition : ∀ a, delightsInAwareness a → terminatesInApprehension a)
    (classification : ∀ a, terminatesInApprehension a → spiritualPleasure a) :
    spiritualPleasure delight := classification delight (cognition delight ownership)

/-- II-II.118.7, co.. The multipurpose intermediate end of wealth helps explain the causal description of avarice as a capital vice. -/
theorem the_exchangeability_of_money_makes_it_an_end_for_many_further_choices
    {G A : Type}
    (purchasable desired : G → Prop)
    (pursuedForWealth : A → Prop)
    (undertakenFor : A → G → Prop)
    (act : A)
    (good : G)
    (endOfChoice : undertakenFor act good)
    (wanted : desired good)
    (priced : purchasable good)
    (instrument : ∀ a g, undertakenFor a g → desired g → purchasable g → pursuedForWealth a) :
    pursuedForWealth act := instrument act good endOfChoice wanted priced

/-- II-II.118.8, co.. Attachment to wealth can withhold help from the needy or prompt deceit about obtaining more. -/
theorem retaining_and_acquiring_wealth_can_generate_different_secondary_vices
    {A : Type}
    (refusesMercy deceivesForGain motivatedByWealth : A → Prop)
    (refusal deceit : A)
    (retention : refusesMercy refusal)
    (acquisition : deceivesForGain deceit)
    (hold : ∀ a, refusesMercy a → motivatedByWealth a)
    (gain : ∀ a, deceivesForGain a → motivatedByWealth a) :
    motivatedByWealth refusal ∧ motivatedByWealth deceit := ⟨hold refusal retention, gain deceit acquisition⟩

end Aquinas.AvariceAndWealth
