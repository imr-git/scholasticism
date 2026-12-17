import Scholasticism.Aquinas.GestureMemoryAndTheCountingOfSigns

namespace Aquinas.ThePortionsOfTheSignAndTheAssemblyRepresented

/-- III.83.5, arg. 7. The objection reads 1 Corinthians 1:13 against breaking the host. It requires transferring the divisibility of the sign to the personal referent. -/
theorem the_pauline_rejection_of_a_divided_christ_excludes_the_fraction_only_if_the_sign_and_christ_are_divided_together
    {E : Type}
    (sign christ : E)
    (broken : E → Prop)
    (intact : ¬ broken christ)
    (transfer : broken sign → broken christ) :
    ¬ broken sign := fun h => intact (transfer h)

/-- III.83.5, ad 7. Aquinas distinguishes the sign’s division from its three significations, the Passion, states of the mystical body and distribution of graces. The distinction established in III.77.7 makes the representative reading compatible with an undivided Christ. -/
theorem the_fraction_can_signify_division_and_distribution_without_dividing_christ_in_the_celebration
    {E : Type}
    (sign christ : E)
    (broken representsDistribution : E → Prop)
    (fraction : broken sign)
    (whole : ¬ broken christ)
    (figural : representsDistribution sign) :
    (sign ≠ christ ∧ representsDistribution sign) ∧ ¬ (∀ x, representsDistribution x → broken christ) := ⟨⟨Aquinas.Tertia.a_fraction_of_the_dimensive_species_does_not_entail_a_fracture_of_christ E sign christ broken fraction whole,figural⟩,fun all => whole (all _ figural)⟩

/-- III.83.5, arg. 8. The objector asks for five pieces on the supposition that each matches a distinct wound. A different division can represent a different subject. -/
theorem a_count_of_five_wounds_would_require_five_portions_if_numerical_correspondence_fixed_the_division_of_the_sign
    (wounds portions : Nat)
    (five : wounds = 5)
    (three : portions = 3) :
    ¬ (wounds = portions) := by
  subst wounds
  subst portions
  decide

/-- III.83.5, ad 8. The reading under Sergius’s name, also in Lombard IV.12 c.4, assigns the portion in the chalice to the risen, the eaten portion to those on earth and the reserved portion to those buried. Aquinas records a changed custom and a rival allocation. -/
theorem the_three_figural_descriptions_of_the_portions_distinguish_communicants_states_while_having_one_body_as_the_sacramental_referent
    {P S B : Type}
    (dipped eaten reserved : P)
    (meaning : P → S)
    (risen living buried : S)
    (referent : P → B)
    (christ : B)
    (first : meaning dipped = risen)
    (second : meaning eaten = living)
    (third : meaning reserved = buried)
    (states : risen ≠ living)
    (whole : ∀ p, referent p = christ) :
    (meaning dipped ≠ meaning eaten ∧ referent dipped = referent eaten) ∧ (meaning reserved = buried ∧ referent reserved = christ) := Lombard.distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent dipped eaten reserved meaning risen living buried referent christ first second third states whole

/-- III.83.5, arg. 9. The objection invokes the consecration of the whole body apart from the blood. An additional temporal premise would have to carry separation forward through all subsequent uses. -/
theorem separate_consecration_would_exclude_mingling_afterwards_if_initial_separation_had_to_be_perpetuated_in_every_subsequent_action
    {R : Type}
    (rite : R)
    (distinctAtConsecration mingledBeforeReceiving : R → Prop)
    (separation : distinctAtConsecration rite)
    (permanentSeparation : ∀ r, distinctAtConsecration r → ¬ mingledBeforeReceiving r) :
    ¬ mingledBeforeReceiving rite := permanentSeparation _ separation

/-- III.83.5, ad 9. The part in the chalice can signify present sharing in the Passion or completed glory. In the separate question of administering it to the people, Aquinas recalls Judas. His earlier distinction between the two occasions determines the reach of that example. -/
theorem the_dipped_bread_given_to_judas_supplies_no_example_of_administering_the_sacrament_to_the_assembly_in_that_form
    {E : Type}
    (meal morsel : E)
    (receivesBody dipped : E → Prop)
    (withOthers : receivesBody meal)
    (dipping : dipped morsel)
    (ordinaryBread : ¬ receivesBody morsel) :
    meal ≠ morsel ∧ (∃ e, dipped e ∧ ¬ receivesBody e) ∧ ¬ (∀ e, dipped e → receivesBody e) := Aquinas.TheInstitutorAtTheSupperAndTheTwoOccasionsOfJudassBread.judass_earlier_reception_with_the_disciples_and_the_later_dipped_morsel_are_two_distinct_occasions meal morsel receivesBody dipped withOthers dipping ordinaryBread

/-- III.83.5, arg. 10. The objection compares taking ordinary food after the body with taking unconsecrated wine after receiving the blood. The comparison assumes that the two subsequent acts have the same function. -/
theorem an_argument_against_the_later_wine_from_the_absence_of_added_food_requires_parity_of_the_two_additions
    {R : Type}
    (food wine : R)
    (anotherNourishment permitted : R → Prop)
    (foodExample : anotherNourishment food ∧ ¬ permitted food)
    (samePurpose : anotherNourishment wine)
    (parity : ∀ a b, anotherNourishment a → anotherNourishment b → (permitted a ↔ permitted b)) :
    ¬ permitted wine := fun h => foodExample.2 ((parity _ _ foodExample.1 samePurpose).mpr h)

/-- III.83.5, ad 10. The text treats the later wine as cleansing and distinguishes the constraint arising in its disciplinary context from another celebration on the same day. -/
theorem liquid_used_for_ablution_has_a_reason_distinct_from_further_nourishment_and_can_be_withheld_when_another_celebration_is_due
    {O : Type}
    (ordinary secondMass : O)
    (aidsCleansing laterCelebration takesAblution : O → Prop)
    (function : aidsCleansing ordinary ∧ aidsCleansing secondMass)
    (schedule : ¬ laterCelebration ordinary ∧ laterCelebration secondMass)
    (usage : ∀ t, aidsCleansing t → ¬ laterCelebration t → takesAblution t)
    (fast : ∀ t, laterCelebration t → ¬ takesAblution t) :
    (takesAblution ordinary ∧ ¬ takesAblution secondMass) ∧ ¬ (∀ t, aidsCleansing t → takesAblution t) := by
  have no := fast _ schedule.2
  exact ⟨⟨usage _ function.1 schedule.1,no⟩,fun h => no (h _ function.2)⟩

/-- III.83.5, arg. 11. The objection invokes Exodus’s deadline concerning the uneaten lamb and treats the deadline as obligatory for a sacramental antitype. -/
theorem the_rule_about_the_paschal_lamb_prohibits_eucharistic_reservation_only_if_its_deadline_is_transferred_to_the_fulfillment
    {D : Type}
    (morning : D)
    (lambReserved hostReserved : D → Prop)
    (exodus : ¬ lambReserved morning)
    (carryover : ∀ d, hostReserved d → lambReserved d) :
    ¬ hostReserved morning := fun h => exodus (carryover _ h)

/-- III.83.5, ad 11. Aquinas distinguishes the particular offering for the present company from other portions reserved for the sick. The already established persistence of the gift beyond the figure’s deadline makes this distinction intelligible. -/
theorem reservation_for_a_sick_person_has_a_different_object_from_leaving_the_portion_of_the_current_communion_until_tomorrow
    {D : Type}
    (morning : D)
    (speciesRemain effective lambKept reservedForSick presentMealLeft : D → Prop)
    (reserve : speciesRemain morning)
    (continues : ∀ d, speciesRemain d → effective d)
    (figure : ¬ lambKept morning)
    (need : reservedForSick morning)
    (usage : ¬ presentMealLeft morning) :
    (effective morning ∧ reservedForSick morning ∧ ¬ presentMealLeft morning) ∧ ¬ (∀ d, effective d → lambKept d) := by
  have h := Aquinas.PlaceMovementAndTheCessationOfARelation.reservation_until_the_next_day_distinguishes_the_duration_of_the_gift_from_the_time_limit_of_its_figure morning speciesRemain effective lambKept reserve continues figure
  exact ⟨⟨h.1,need,usage⟩,h.2⟩

/-- III.83.5, arg. 12. The objection takes plural grammar to require more than one listener immediately before the priest. It raises a problem about private celebration with a single minister. -/
theorem an_address_in_the_plural_seems_inappropriate_to_one_listener_if_its_number_counts_only_persons_physically_present
    {C : Type}
    (privateRite : C)
    (oneRespondent pluralAddress acceptable : C → Prop)
    (participants : oneRespondent privateRite)
    (speech : pluralAddress privateRite)
    (literal : ∀ c, oneRespondent c → pluralAddress c → ¬ acceptable c) :
    ¬ acceptable privateRite := literal _ participants speech

/-- III.83.5, ad 12. The canon attributed to Soter concerns solemn celebration with at least two responding. In a private celebration Aquinas lets one minister answer on behalf of the people. The two contexts have different representational conditions. -/
theorem one_respondent_can_speak_for_a_plural_assembly_so_the_grammatical_number_need_not_count_the_immediate_respondents
    {C : Type}
    (privateRite : C)
    (oneRespondent representsPeople pluralFitting : C → Prop)
    (one : oneRespondent privateRite)
    (proxy : representsPeople privateRite)
    (voice : ∀ c, representsPeople c → pluralFitting c) :
    (oneRespondent privateRite ∧ pluralFitting privateRite) ∧ ¬ (∀ c, oneRespondent c → ¬ pluralFitting c) := by
  have h := voice _ proxy
  exact ⟨⟨one,h⟩,fun general => general _ one h⟩

end Aquinas.ThePortionsOfTheSignAndTheAssemblyRepresented
