import Scholasticism.Aquinas.TheSensesOfRisingItsDateAndItsAgent
import Scholasticism.Aquinas.NamingTheSacrificeAndIdentifyingTheVictim

namespace Aquinas.TheTimeOfTheEventAndTheTimeOfItsFruit

/-- III.83.2, arg. 1. The objection quotes Augustine on Easter making the historical Passion vividly present to a hearer. Its chronological conclusion requires every Eucharistic occasion to fall under that annual observance. -/
theorem an_annual_public_memorial_would_limit_the_eucharist_to_one_day_if_it_exhausted_the_purpose_of_every_celebration
    {D : Type}
    (ordinary : D)
    (annual paschalMemorial eucharistic : D → Prop)
    (ordinaryDay : ¬ annual ordinary)
    (scope : ∀ d, paschalMemorial d → annual d)
    (identityOfPurpose : ∀ d, eucharistic d → paschalMemorial d) :
    ¬ eucharistic ordinary := fun h => ordinaryDay (scope _ (identityOfPurpose _ h))

/-- III.83.2, ad 1. Aquinas distinguishes the historical completion in Christ from the frequent application of its fruit. Lombard IV.12 c.6 reasons from recurring need while preserving the sufficiency of the one offering. -/
theorem recurring_need_among_the_members_can_call_for_two_celebrations_even_when_the_passion_in_the_head_was_accomplished_once
    {D : Type}
    (first later : D)
    (need fitting : D → Prop)
    (offeringInsufficient : Prop)
    (days : first ≠ later)
    (earlyNeed : need first)
    (laterNeed : need later)
    (remedy : ∀ d, need d → fitting d)
    (sufficiency : ¬ offeringInsufficient) :
    (∃ a b, a ≠ b ∧ fitting a ∧ fitting b) ∧ ¬ offeringInsufficient := Lombard.continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient first later need fitting offeringInsufficient days earlyNeed laterNeed remedy sufficiency

/-- III.83.2, arg. 2. The objector juxtaposes the absence of consecration on the annual remembrance of the Passion with several Christmas celebrations. The contrast defeats a simple rule that a day’s consecrations track its remembrance of the Passion alone. -/
theorem the_good_friday_and_christmas_comparison_challenges_an_order_of_celebration_determined_only_by_explicit_commemoration_of_the_passion
    {D : Type}
    (friday christmas : D)
    (passionDay hasConsecration : D → Prop)
    (dates : passionDay friday ∧ ¬ passionDay christmas)
    (usage : ¬ hasConsecration friday ∧ hasConsecration christmas) :
    ¬ (∀ d, passionDay d → hasConsecration d) ∧ ¬ (∀ d, hasConsecration d → passionDay d) := ⟨fun h => usage.1 (h _ dates.1),fun h => dates.2 (h _ usage.2)⟩

/-- III.83.2, ad 2. The reply distinguishes a new figure of the Passion from receiving its fruit on the day it is commemorated as historically accomplished. Reservation relates two dates. The Christmas readings concern three nativities and rest on different considerations. -/
theorem receiving_on_good_friday_from_the_previous_days_reservation_can_supply_the_fruit_without_a_new_consecration_on_friday
    {D : Type}
    (thursday friday : D)
    (reservedFrom : D → D → Prop)
    (newConsecration canReceive participates : D → Prop)
    (reservation : reservedFrom thursday friday)
    (transfer : ∀ d e, reservedFrom d e → canReceive e)
    (sharing : ∀ e, canReceive e → participates e)
    (observance : ¬ newConsecration friday) :
    (participates friday ∧ ¬ newConsecration friday) ∧ ¬ (∀ d, participates d → newConsecration d) := by
  have h := sharing _ (transfer _ _ reservation)
  exact ⟨⟨h,observance⟩,fun every => observance (every _ h)⟩

/-- III.83.2, arg. 3. The objection moves from the historical time at the Supper to the time required of the Church. A premise about how far imitation extends is necessary. -/
theorem the_institution_at_evening_yields_a_fixed_hour_for_every_later_celebration_only_if_imitation_extends_to_the_hour
    {T : Type}
    (supper : T)
    (usedAtInstitution evening requiredLater : T → Prop)
    (history : usedAtInstitution supper ∧ evening supper)
    (imitation : ∀ t, usedAtInstitution t → requiredLater t) :
    ∃ t, evening t ∧ requiredLater t := ⟨supper,history.2,imitation _ history.1⟩

/-- III.83.2, ad 3. Christ chose the final gift at departure to impress it on memory. The third, sixth and ninth hours in the subsequent liturgy are interpreted by events in the Passion narrative and Pentecost. The two purposes impose no identity of hour. -/
theorem the_last_gifts_memorial_purpose_and_the_hours_marking_the_passion_supply_different_reasons_for_two_times
    {E T : Type}
    (gift : E)
    (rememberedHour : T)
    (givenAtDeparture recallsPassion fixesMemory : E → Prop)
    (marksPassion fitting : T → Prop)
    (supper : givenAtDeparture gift)
    (content : recallsPassion gift)
    (pedagogy : ∀ x, givenAtDeparture x → recallsPassion x → fixesMemory x)
    (event : marksPassion rememberedHour)
    (calendar : ∀ t, marksPassion t → fitting t) :
    fixesMemory gift ∧ fitting rememberedHour := ⟨Aquinas.Tertia.a_final_gift_before_departure_can_strengthen_the_memory_of_its_content E gift givenAtDeparture recallsPassion fixesMemory supper content pedagogy,calendar _ event⟩

/-- III.83.2, arg. 4. The objection takes the beginning of the day from the calendar reckoning used earlier and reads it into Leo’s allowance for the first part of the day. -/
theorem a_civil_day_beginning_at_midnight_generates_a_liturgical_permission_only_if_its_first_part_is_the_one_named_by_leo
    {T : Type}
    (afterMidnight : T)
    (civilBeginning leosFirstPart permitted : T → Prop)
    (hour : civilBeginning afterMidnight)
    (identification : ∀ t, civilBeginning t → leosFirstPart t)
    (permission : ∀ t, leosFirstPart t → permitted t) :
    permitted afterMidnight := permission _ (identification _ hour)

/-- III.83.2, ad 4. Aquinas reads Mark’s sun risen of its earliest light and John’s remaining darkness of the same dawn. The earlier calendrical argument in III.53.2 supplies the temporal distinction. Christmas and Easter vigil receive special treatment. -/
theorem the_womens_arrival_can_belong_to_the_beginning_of_liturgical_day_while_darkness_remains_and_the_solar_disk_is_still_unseen
    {T : Type}
    (dawn : T)
    (someDarkness liturgicalDay solarDiskVisible : T → Prop)
    (john : someDarkness dawn)
    (mark : liturgicalDay dawn)
    (beforeDisk : ¬ solarDiskVisible dawn) :
    (liturgicalDay dawn ∧ someDarkness dawn) ∧ ¬ (∀ t, liturgicalDay t → solarDiskVisible t) := Aquinas.TheSensesOfRisingItsDateAndItsAgent.dawn_can_count_in_the_third_calendar_day_while_some_darkness_remains dawn someDarkness liturgicalDay solarDiskVisible john mark beforeDisk

/-- III.83.2, arg. 5. The objection reads the prayer for frequent celebration as imposing a monotone rule. The frequency counseled would have to authorize every more frequent alternative. -/
theorem the_prayer_for_frequent_celebration_entails_unrestricted_repetition_within_a_day_only_with_a_maxim_about_increasing_frequency
    {S : Type}
    (usual repeated : S)
    (moreFrequent : S → S → Prop)
    (commended permitted : S → Prop)
    (prayer : commended usual)
    (increase : moreFrequent repeated usual)
    (extension : ∀ x y, commended x → moreFrequent y x → permitted y) :
    permitted repeated := extension _ _ prayer increase

/-- III.83.2, ad 5. The cited norms distinguish a second celebration under necessity or at Christmas from multiplication for money or flattery. The example separates numerical frequency from sufficient purpose. -/
theorem alexanders_warning_about_profit_and_innocents_named_exceptions_do_not_license_every_more_frequent_schedule
    {O : Type}
    (necessary forProfit : O)
    (multiple need greed licit : O → Prop)
    (both : multiple necessary ∧ multiple forProfit)
    (cause : need necessary)
    (aim : greed forProfit)
    (exceptionRule : ∀ occasion, multiple occasion → need occasion → licit occasion)
    (abuse : ∀ occasion, multiple occasion → greed occasion → ¬ licit occasion) :
    (licit necessary ∧ ¬ licit forProfit) ∧ ¬ (∀ occasion, multiple occasion → licit occasion) := by
  have no := abuse _ both.2 aim
  exact ⟨⟨exceptionRule _ both.1 cause,no⟩,fun h => no (h _ both.2)⟩

/-- III.83.2, s. c.. Aquinas appeals to ecclesial custom kept according to the statutes of the canons. The warrant depends on treating a practice so regulated as evidence for its fittingness. -/
theorem the_established_time_receives_a_normative_ground_from_custom_observed_according_to_the_canons
    {S : Type}
    (times : S)
    (customary canonicallyOrdered warranted : S → Prop)
    (custom : customary times)
    (order : canonicallyOrdered times)
    (authority : ∀ s, customary s → canonicallyOrdered s → warranted s) :
    warranted times := authority _ custom order

/-- III.83.2, co.. Aquinas applies the two respects distinguished in the preceding article. Daily benefit supports regular celebration. The historical hours give the ordinary interval for the solemn rite. The daily-bread witness addresses the first ground. -/
theorem the_frequency_answering_recurring_need_and_the_hour_recalling_the_passion_follow_from_independent_grounds
    {D H : Type}
    (day : D)
    (hour : H)
    (needsFruit fittingDay : D → Prop)
    (recallsPassion fittingHour : H → Prop)
    (need : needsFruit day)
    (application : ∀ d, needsFruit d → fittingDay d)
    (history : recallsPassion hour)
    (commemoration : ∀ t, recallsPassion t → fittingHour t) :
    fittingDay day ∧ fittingHour hour := Aquinas.Tertia.daily_celebration_can_be_grounded_in_a_daily_need_while_hour_of_day_commemorates_the_passion D H day hour needsFruit fittingDay recallsPassion fittingHour need application history commemoration

end Aquinas.TheTimeOfTheEventAndTheTimeOfItsFruit
