theory The_Time_Of_The_Event_And_The_Time_Of_Its_Fruit
  imports The_Senses_Of_Rising_Its_Date_And_Its_Agent Naming_The_Sacrifice_And_Identifying_The_Victim
begin

lemma an_annual_public_memorial_would_limit_the_eucharist_to_one_day_if_it_exhausted_the_purpose_of_every_celebration:
  fixes ordinary :: "'d"
    and annual paschalMemorial eucharistic :: "'d \<Rightarrow> bool"
  assumes "\<not> annual ordinary"
    "\<forall> d. paschalMemorial d \<longrightarrow> annual d"
    "\<forall> d. eucharistic d \<longrightarrow> paschalMemorial d"
  shows "\<not> eucharistic ordinary"
  using assms by blast

lemma recurring_need_among_the_members_can_call_for_two_celebrations_even_when_the_passion_in_the_head_was_accomplished_once:
  fixes first later :: "'d"
    and need fitting :: "'d \<Rightarrow> bool"
    and offeringInsufficient :: "bool"
  assumes "first \<noteq> later"
    "need first"
    "need later"
    "\<forall> d. need d \<longrightarrow> fitting d"
    "\<not> offeringInsufficient"
  shows "(\<exists> a b. a \<noteq> b \<and> fitting a \<and> fitting b) \<and> \<not> offeringInsufficient"
  by (rule continuing_need_for_the_remedy_can_explain_repeated_reception_without_supposing_the_historical_offering_deficient[where first=first and later=later and needsRemedy=need and callsForReception=fitting and offeringDeficient=offeringInsufficient, OF assms(1-5)])

lemma the_good_friday_and_christmas_comparison_challenges_an_order_of_celebration_determined_only_by_explicit_commemoration_of_the_passion:
  fixes friday christmas :: "'d"
    and passionDay hasConsecration :: "'d \<Rightarrow> bool"
  assumes "passionDay friday \<and> \<not> passionDay christmas"
    "\<not> hasConsecration friday \<and> hasConsecration christmas"
  shows "\<not> (\<forall> d. passionDay d \<longrightarrow> hasConsecration d) \<and> \<not> (\<forall> d. hasConsecration d \<longrightarrow> passionDay d)"
  using assms by blast

lemma receiving_on_good_friday_from_the_previous_days_reservation_can_supply_the_fruit_without_a_new_consecration_on_friday:
  fixes thursday friday :: "'d"
    and reservedFrom :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and newConsecration canReceive participates :: "'d \<Rightarrow> bool"
  assumes "reservedFrom thursday friday"
    "\<forall> d e. reservedFrom d e \<longrightarrow> canReceive e"
    "\<forall> e. canReceive e \<longrightarrow> participates e"
    "\<not> newConsecration friday"
  shows "(participates friday \<and> \<not> newConsecration friday) \<and> \<not> (\<forall> d. participates d \<longrightarrow> newConsecration d)"
  using assms by blast

lemma the_institution_at_evening_yields_a_fixed_hour_for_every_later_celebration_only_if_imitation_extends_to_the_hour:
  fixes supper :: "'t"
    and usedAtInstitution evening requiredLater :: "'t \<Rightarrow> bool"
  assumes "usedAtInstitution supper \<and> evening supper"
    "\<forall> t. usedAtInstitution t \<longrightarrow> requiredLater t"
  shows "\<exists> t. evening t \<and> requiredLater t"
  using assms by blast

lemma the_last_gifts_memorial_purpose_and_the_hours_marking_the_passion_supply_different_reasons_for_two_times:
  fixes gift :: "'e"
    and rememberedHour :: "'t"
    and givenAtDeparture recallsPassion fixesMemory :: "'e \<Rightarrow> bool"
    and marksPassion fitting :: "'t \<Rightarrow> bool"
  assumes "givenAtDeparture gift"
    "recallsPassion gift"
    "\<forall> x. givenAtDeparture x \<longrightarrow> recallsPassion x \<longrightarrow> fixesMemory x"
    "marksPassion rememberedHour"
    "\<forall> t. marksPassion t \<longrightarrow> fitting t"
  shows "fixesMemory gift \<and> fitting rememberedHour"
proof -
  have h: "fixesMemory gift" by (rule a_final_gift_before_departure_can_strengthen_the_memory_of_its_content[where gift=gift and givenAtDeparture=givenAtDeparture and recallsPassion=recallsPassion and fixesMemory=fixesMemory, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma a_civil_day_beginning_at_midnight_generates_a_liturgical_permission_only_if_its_first_part_is_the_one_named_by_leo:
  fixes afterMidnight :: "'t"
    and civilBeginning leosFirstPart permitted :: "'t \<Rightarrow> bool"
  assumes "civilBeginning afterMidnight"
    "\<forall> t. civilBeginning t \<longrightarrow> leosFirstPart t"
    "\<forall> t. leosFirstPart t \<longrightarrow> permitted t"
  shows "permitted afterMidnight"
  using assms by blast

lemma the_womens_arrival_can_belong_to_the_beginning_of_liturgical_day_while_darkness_remains_and_the_solar_disk_is_still_unseen:
  fixes dawn :: "'t"
    and someDarkness liturgicalDay solarDiskVisible :: "'t \<Rightarrow> bool"
  assumes "someDarkness dawn"
    "liturgicalDay dawn"
    "\<not> solarDiskVisible dawn"
  shows "(liturgicalDay dawn \<and> someDarkness dawn) \<and> \<not> (\<forall> t. liturgicalDay t \<longrightarrow> solarDiskVisible t)"
  by (rule dawn_can_count_in_the_third_calendar_day_while_some_darkness_remains[where dawn=dawn and darkness=someDarkness and thirdDate=liturgicalDay and daylight=solarDiskVisible, OF assms(1-3)])

lemma the_prayer_for_frequent_celebration_entails_unrestricted_repetition_within_a_day_only_with_a_maxim_about_increasing_frequency:
  fixes usual repeated :: "'s"
    and moreFrequent :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and commended permitted :: "'s \<Rightarrow> bool"
  assumes "commended usual"
    "moreFrequent repeated usual"
    "\<forall> x y. commended x \<longrightarrow> moreFrequent y x \<longrightarrow> permitted y"
  shows "permitted repeated"
  using assms by blast

lemma alexanders_warning_about_profit_and_innocents_named_exceptions_do_not_license_every_more_frequent_schedule:
  fixes necessary forProfit :: "'o"
    and multiple need greed licit :: "'o \<Rightarrow> bool"
  assumes "multiple necessary \<and> multiple forProfit"
    "need necessary"
    "greed forProfit"
    "\<forall> occasion. multiple occasion \<longrightarrow> need occasion \<longrightarrow> licit occasion"
    "\<forall> occasion. multiple occasion \<longrightarrow> greed occasion \<longrightarrow> \<not> licit occasion"
  shows "(licit necessary \<and> \<not> licit forProfit) \<and> \<not> (\<forall> occasion. multiple occasion \<longrightarrow> licit occasion)"
  using assms by blast

lemma the_established_time_receives_a_normative_ground_from_custom_observed_according_to_the_canons:
  fixes times :: "'s"
    and customary canonicallyOrdered warranted :: "'s \<Rightarrow> bool"
  assumes "customary times"
    "canonicallyOrdered times"
    "\<forall> s. customary s \<longrightarrow> canonicallyOrdered s \<longrightarrow> warranted s"
  shows "warranted times"
  using assms by blast

lemma the_frequency_answering_recurring_need_and_the_hour_recalling_the_passion_follow_from_independent_grounds:
  fixes day :: "'d"
    and hour :: "'h"
    and needsFruit fittingDay :: "'d \<Rightarrow> bool"
    and recallsPassion fittingHour :: "'h \<Rightarrow> bool"
  assumes "needsFruit day"
    "\<forall> d. needsFruit d \<longrightarrow> fittingDay d"
    "recallsPassion hour"
    "\<forall> t. recallsPassion t \<longrightarrow> fittingHour t"
  shows "fittingDay day \<and> fittingHour hour"
  by (rule daily_celebration_can_be_grounded_in_a_daily_need_while_hour_of_day_commemorates_the_passion[where day=day and hour=hour and needsRemedy=needsFruit and fitsCelebration=fittingDay and recallsPassion=recallsPassion and fitsSolemnHour=fittingHour, OF assms(1-4)])

end
