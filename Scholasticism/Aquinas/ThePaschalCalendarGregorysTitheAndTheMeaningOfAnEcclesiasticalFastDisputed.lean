import Scholasticism.Aquinas.TheCommonDeterminationOfAnObservanceAndTheIntentionOfItsLegislatorDisputed

namespace Aquinas.ThePaschalCalendarGregorysTitheAndTheMeaningOfAnEcclesiasticalFastDisputed

/-- II-II.147.5, arg. 1. The objector combines Matthew 4 and the injunction to imitation in 1 Corinthians 4. The placement after Epiphany needs a rule transferring the temporal ordering from Christ’s baptism to its annual commemoration. -/
theorem imitating_christ_after_his_baptism_fixes_a_calendar_date_only_if_imitating_the_act_requires_its_same_relative_time
    {A : Type}
    (imitates placedAfterBaptismFeast : A → Prop)
    (communityFast : A)
    (imitative : imitates communityFast)
    (transfer : ∀ a, imitates a → placedAfterBaptismFeast a) :
    placedAfterBaptismFeast communityFast := transfer communityFast imitative

/-- II-II.147.5, arg. 2. The objection invokes Zechariah 8 and the status of the old ceremonial law. Merely having four observances is insufficient for identity of the commemorations. A different intention can distinguish them. -/
theorem zechariahs_four_named_months_challenge_the_quarterly_observance_only_if_their_calendar_or_commemoration_is_identified
    {R : Type}
    (numberOfOccasions : R → Nat)
    (purpose : R → R)
    (ancient quarterly : R)
    (four : numberOfOccasions ancient = numberOfOccasions quarterly)
    (memory : purpose ancient ≠ purpose quarterly) :
    numberOfOccasions ancient = numberOfOccasions quarterly ∧ ancient ≠ quarterly := ⟨four,fun h => memory (congrArg purpose h)⟩

/-- II-II.147.5, arg. 3. The objection invokes Augustine’s joyful fast and Easter joy to infer a commanded observance. The inference needs a transition from appropriateness to ecclesiastical obligation. -/
theorem a_joyful_fast_yields_a_requirement_at_the_resurrection_feast_only_if_every_fitting_practice_is_mandated
    {T : Type}
    (suitableForJoyfulPractice commanded : T → Prop)
    (paschalSeason : T)
    (joy : suitableForJoyfulPractice paschalSeason)
    (legislation : ∀ t, suitableForJoyfulPractice t → commanded t) :
    commanded paschalSeason := legislation paschalSeason joy

/-- II-II.147.5, s. c.. The contrary appeals to customary observance. Aquinas explains preparation by the baptismal and paschal mysteries and cites Gregory’s symbolic computations. The formalization checks the arithmetic under the stated 360-day comparison without making it the length of a civil year. -/
theorem preparation_for_paschal_baptism_and_the_arithmetic_of_gregorys_tithe_are_distinct_parts_of_the_account_of_lenten_custom
    {T : Type}
    (precedesBaptism preparatory fittingForFast : T → Prop)
    (lent : T)
    (order : precedesBaptism lent)
    (vigil : ∀ t, precedesBaptism t → preparatory t)
    (purpose : ∀ t, preparatory t → fittingForFast t) :
    fittingForFast lent ∧ (4 * 10 : Nat) = 40 ∧ (6 * 6 : Nat) * 10 = 360 := ⟨Aquinas.FastingAndItsEnds.preparation_for_easter_gives_a_reason_for_a_seasonal_fast precedesBaptism preparatory fittingForFast lent order vigil purpose,by decide⟩

/-- II-II.147.5, ad 1. Aquinas reads Christ’s baptism as commending the sacrament to others while distinguishing Christ’s own standing and need for preparation. The inference that imitation always copies the exemplar’s temporal relation therefore fails. -/
theorem the_exemplary_role_of_christs_baptism_can_require_different_preparation_in_christ_and_in_the_recipient
    {P : Type}
    (preparesBefore bearsWitnessToBaptism : P → Prop)
    (exemplar recipient : P)
    (christ : bearsWitnessToBaptism exemplar ∧ ¬ preparesBefore exemplar)
    (disciple : preparesBefore recipient) :
    bearsWitnessToBaptism exemplar ∧ exemplar ≠ recipient := ⟨christ.1,fun h => christ.2 (h ▸ disciple)⟩

/-- II-II.147.5, ad 2. The reply assigns the fasts in named months to particular events in the history of Israel, including the tablets and the Temple, which differ from the Christian quarterly ordination calendar. Fourfold recurrence cannot identify their intention. -/
theorem the_same_annual_frequency_is_compatible_with_distinct_occasions_and_historical_reasons
    {R : Type}
    (recurringFourfold : R → Prop)
    (commemorates : R → R → Prop)
    (ancient ecclesial historicalEvent : R)
    (counts : recurringFourfold ancient ∧ recurringFourfold ecclesial)
    (old : commemorates ancient historicalEvent)
    (different : ¬ commemorates ecclesial historicalEvent) :
    recurringFourfold ancient ∧ recurringFourfold ecclesial ∧ ancient ≠ ecclesial := ⟨counts.1,counts.2,fun h => different (h ▸ old)⟩

/-- II-II.147.5, ad 3. The reply distinguishes a free prompting associated with joy from a common statute for penitential observance. The earlier reading of Augustine supplies a fitting practice outside the class of mourning. -/
theorem a_joyful_practice_under_the_impulse_of_the_spirit_need_not_fall_under_a_common_penitential_precept
    {A : Type}
    (mournful joyous fittingForPerfect : A → Prop)
    (contemplative : A)
    (augustine : joyous contemplative ∧ fittingForPerfect contemplative)
    (modes : ∀ a, joyous a → ¬ mournful a) :
    ∃ a, fittingForPerfect a ∧ ¬ mournful a := Aquinas.TheCommonDeterminationOfAnObservanceAndTheIntentionOfItsLegislatorDisputed.the_three_readings_of_the_bridegroom_saying_do_not_all_exclude_every_spiritually_joyful_observance mournful joyous fittingForPerfect contemplative augustine modes

theorem fixing_one_coordinate_of_an_observance_need_not_fix_its_other_coordinate : ∃ x y : Nat × Nat, x.1 = y.1 ∧ x.2 ≠ y.2 := ⟨(1,2),(1,3),rfl,by decide⟩

/-- II-II.147.6, arg. 2. The objection transfers a judgment about the Eucharistic fast to an ecclesiastical observance. Two rules can give different judgments on the very same act. The historical force of Aquinas’s reply turns on that distinction. -/
theorem an_item_that_ends_one_kind_of_fast_need_not_end_a_distinct_kind_without_a_common_rule
    {R A : Type}
    (defeats : A → R → Prop)
    (act : A)
    (first second : R)
    (original : defeats act first)
    (difference : ¬ defeats act second) :
    ¬ (∀ a, defeats a first → defeats a second) := fun h => difference (h act original)

/-- II-II.147.6, arg. 3. The objection classifies electuaries as food while noting their actual use outside a meal. The reply distinguishes an incidental property from principal purpose. An instance with the property and another principal purpose defeats their necessary equivalence. -/
theorem the_fact_that_a_preparation_has_some_nutritive_effect_does_not_decide_its_principal_use
    {A : Type}
    (nourishes principallyFood : A → Prop)
    (preparation : A)
    (material : nourishes preparation)
    (therapeuticPurpose : ¬ principallyFood preparation) :
    ¬ (∀ a, nourishes a → principallyFood a) := fun h => therapeuticPurpose (h preparation material)

/-- II-II.147.6, s. c.. The contrary invokes a common Christian custom. The article defends its medieval practice conditionally on both restraint and preservation. The historical premise about sufficiency remains an assumption. -/
theorem the_report_of_common_custom_is_defended_under_two_explicit_conditions_in_aquinass_historical_rationale
    {R : Type}
    (restrains sustains fitsEnds : R → Prop)
    (rule : R)
    (first : restrains rule)
    (historical : sustains rule)
    (standard : ∀ r, restrains r → sustains r → fitsEnds r) :
    fitsEnds rule := Aquinas.FastingAndItsEnds.the_historical_meal_rule_answers_two_distinct_conditions restrains sustains fitsEnds rule first historical standard

/-- II-II.147.6, ad 1. Aquinas appeals to the different needs of different individuals to reject a single fixed quantity applicable to all. If two individual requirements are unequal, no constant equals both. -/
theorem distinct_personal_requirements_cannot_both_equal_one_uniform_quantity
    {P : Type}
    (requirement : P → Nat)
    (first second : P)
    (different : requirement first ≠ requirement second) :
    ¬ (∃ n, ∀ p, requirement p = n) := by
  rintro ⟨n,h⟩
  exact different ((h first).trans (h second).symm)

/-- II-II.147.6, ad 2. The reply distinguishes a natural fast associated with his era’s Eucharistic discipline from the particular restrictions ecclesiastical lawmakers intend. A common name leaves room for distinct rulings about the same act and a separate judgment about moral moderation. -/
theorem the_historical_rule_for_one_observance_does_not_transfer_to_another_merely_because_both_are_called_fasting
    {R A : Type}
    (calledFast : R → Prop)
    (infringes : A → R → Prop)
    (eucharistic ecclesial : R)
    (act : A)
    (name : calledFast eucharistic ∧ calledFast ecclesial)
    (ritual : infringes act eucharistic)
    (intention : ¬ infringes act ecclesial) :
    calledFast ecclesial ∧ eucharistic ≠ ecclesial := ⟨name.2,fun h => intention (h ▸ ritual)⟩

/-- II-II.147.6, ad 3. In answering the case of electuaries Aquinas distinguishes their ordinary medicinal purpose from the case of a deliberate substitution. The distinction turns on how the item is used. This reading records the medieval argument about descriptions of actions. -/
theorem the_same_material_preparation_can_be_used_medicinally_or_as_food_with_different_legal_descriptions
    {A O : Type}
    (uses : A → O → Prop)
    (medicinal foodUse : A → Prop)
    (first second : A)
    (preparation : O)
    (usual : uses first preparation ∧ medicinal first)
    (other : uses second preparation ∧ foodUse second)
    (differentPurpose : ∀ a, foodUse a → ¬ medicinal a) :
    uses first preparation ∧ uses second preparation ∧ first ≠ second := ⟨usual.1,other.1,fun h => differentPurpose second other.2 (h ▸ usual.2)⟩

end Aquinas.ThePaschalCalendarGregorysTitheAndTheMeaningOfAnEcclesiasticalFastDisputed
