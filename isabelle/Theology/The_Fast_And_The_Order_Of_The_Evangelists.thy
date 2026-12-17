theory The_Fast_And_The_Order_Of_The_Evangelists
  imports External_Suggestion_And_Faith_From_Hearing
begin

lemma excluding_a_permanently_austere_regimen_does_not_by_itself_exclude_a_particular_fast:
  fixes desert commonMeal :: "'t"
    and fasts :: "'t \<Rightarrow> bool"
  assumes "fasts desert"
    "\<not> fasts commonMeal"
  shows "(\<not> (\<forall> t. fasts t)) \<and> (\<exists> t. fasts t)"
  using assms by blast

lemma a_preparatory_fast_can_be_completed_before_the_common_life_of_preaching:
  fixes desert table :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and prepared communicates fasts :: "'t \<Rightarrow> bool"
    and completed :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "earlier desert table"
    "prepared desert"
    "communicates table"
    "\<forall> s t. completed s t \<longleftrightarrow> earlier s t \<and> prepared s \<and> communicates t"
    "fasts desert"
    "\<not> fasts table"
  shows "(completed desert table \<and> fasts desert) \<and> \<not> (\<forall> t. fasts t)"
proof -
  have completedLife: "completed desert table" by (rule the_prior_desert_fast_and_later_table_fellowship_can_complete_successive_parts_of_one_teaching_life[where retreat=desert and table=table and earlier=earlier and prepared=prepared and communicates=communicates and completed=completed, OF assms(1-4)])
  with assms(5,6) show ?thesis by blast
qed

lemma a_contemporaneous_reading_of_mark_would_exclude_an_exclusively_subsequent_trial_if_the_events_were_identical:
  fixes markTrial matthewTrial :: "'e"
    and duringFast :: "'e \<Rightarrow> bool"
  assumes "duringFast markTrial"
    "markTrial = matthewTrial"
  shows "duringFast matthewTrial"
  using assms by simp

lemma bedes_reading_can_distinguish_a_trial_during_the_fast_from_the_narrated_encounters_after_it:
  fixes other narrated :: "'e"
    and duringFast afterFast :: "'e \<Rightarrow> bool"
  assumes "duringFast other"
    "afterFast narrated"
    "\<forall> e. afterFast e \<longrightarrow> \<not> duringFast e"
  shows "(\<exists> e. duringFast e) \<and> (\<exists> e. afterFast e) \<and> other \<noteq> narrated"
  using assms by auto

lemma an_unrecorded_second_preparatory_fast_counts_against_the_first_only_if_all_encounters_require_the_same_preparation:
  fixes desert passion :: "'e"
    and prefacedByFast :: "'e \<Rightarrow> bool"
  assumes "\<not> prefacedByFast passion"
    "prefacedByFast desert \<longrightarrow> prefacedByFast passion"
  shows "\<not> prefacedByFast desert"
  using assms by blast

lemma the_return_at_the_passion_may_share_opposition_with_the_desert_while_differing_in_form:
  fixes desert passion :: "'e"
    and opposed openConflict :: "'e \<Rightarrow> bool"
  assumes "opposed desert \<and> \<not> openConflict desert"
    "opposed passion \<and> openConflict passion"
  shows "(opposed desert \<and> opposed passion) \<and> \<not> (\<forall> e. opposed e \<longrightarrow> openConflict e)"
  using assms by blast

lemma matthews_sequence_places_the_approach_of_the_tempter_after_the_fast_through_the_intermediate_hunger:
  fixes endFast hunger approach :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "earlier endFast hunger"
    "earlier hunger approach"
    "\<forall> a b c. earlier a b \<longrightarrow> earlier b c \<longrightarrow> earlier a c"
  shows "earlier endFast approach"
  using assms by blast

lemma the_feeding_miracle_excludes_a_disordered_motive_in_the_bread_proposal_only_if_moral_judgment_tracks_the_outward_effect_alone:
  fixes crowd stones :: "'a"
    and providesBread disordered :: "'a \<Rightarrow> bool"
  assumes "providesBread crowd \<and> \<not> disordered crowd"
    "providesBread stones"
    "\<forall> a b. providesBread a \<longrightarrow> providesBread b \<longrightarrow> (disordered a \<longleftrightarrow> disordered b)"
  shows "\<not> disordered stones"
  using assms by blast

lemma natural_hunger_and_a_missing_ordinary_supply_are_distinct_conditions_in_the_comparison_of_the_food_miracles:
  fixes crowd proposed :: "'e"
    and hungry ordinarySupply requiresExtraordinary :: "'e \<Rightarrow> bool"
  assumes "hungry crowd \<and> \<not> ordinarySupply crowd"
    "hungry proposed \<and> ordinarySupply proposed"
    "\<forall> e. requiresExtraordinary e \<longleftrightarrow> hungry e \<and> \<not> ordinarySupply e"
  shows "(requiresExtraordinary crowd \<and> \<not> requiresExtraordinary proposed) \<and> \<not> (\<forall> e. hungry e \<longrightarrow> requiresExtraordinary e)"
  using assms by blast

lemma a_lowering_of_the_body_conflicts_with_vainglory_only_when_bodily_and_intended_elevation_are_confused:
  fixes temple :: "'a"
    and lowersBody seeksGlory :: "'a \<Rightarrow> bool"
  assumes "lowersBody temple"
    "\<forall> a. lowersBody a \<longrightarrow> \<not> seeksGlory a"
  shows "\<not> seeksGlory temple"
  using assms by blast

lemma the_same_outward_abasement_can_serve_a_desire_to_be_admired:
  fixes displayAct :: "'a"
    and outwardlyLow seeksAdmiration :: "'a \<Rightarrow> bool"
  assumes "outwardlyLow displayAct \<and> seeksAdmiration displayAct"
  shows "(\<exists> a. outwardlyLow a \<and> seeksAdmiration a) \<and> \<not> (\<forall> a. outwardlyLow a \<longrightarrow> \<not> seeksAdmiration a)"
  using assms by blast

lemma the_objection_from_two_sins_depends_on_giving_each_proposal_only_one_moral_object:
  fixes offer :: "'a"
    and riches worship :: "'o"
    and proposes :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "proposes offer riches \<and> proposes offer worship"
    "riches \<noteq> worship"
  shows "\<not> (\<forall> a x y. proposes a x \<longrightarrow> proposes a y \<longrightarrow> x = y)"
  using assms by blast

lemma an_unlawful_condition_for_obtaining_riches_can_disclose_the_disorder_in_the_desire_for_them:
  fixes offer :: "'a"
    and dominion worship :: "'o"
    and endOf meansOf :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and illicit :: "'o \<Rightarrow> bool"
    and conditionalDisorder :: "'a \<Rightarrow> bool"
  assumes "endOf offer dominion \<and> meansOf offer worship"
    "illicit worship"
    "\<forall> a x y. endOf a x \<longrightarrow> meansOf a y \<longrightarrow> illicit y \<longrightarrow> conditionalDisorder a"
  shows "conditionalDisorder offer \<and> (\<exists> x. meansOf offer x \<and> illicit x)"
  using assms by blast

lemma seven_vices_would_require_seven_trials_only_if_one_trial_could_represent_at_most_one_vice:
  fixes represented trials allVices :: "nat"
  assumes "trials = 3"
    "allVices = 7"
    "represented \<le> trials"
  shows "represented < allVices"
  using assms by arith

lemma representation_of_the_causes_of_desire_can_cover_every_fault_without_enumerating_one_trial_per_fault:
  fixes pleasure glory power :: "'c"
    and root :: "'v \<Rightarrow> 'c"
    and represented :: "'c \<Rightarrow> bool"
  assumes "\<forall> v. root v = pleasure \<or> root v = glory \<or> root v = power"
    "represented pleasure \<and> represented glory \<and> represented power"
  shows "\<forall> v. represented (root v)"
  using assms by metis

lemma inverting_two_episodes_contradicts_both_accounts_only_when_narrative_order_is_taken_as_strict_chronology_in_each:
  fixes temple kingdoms :: "'e"
    and beforeInTime :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "beforeInTime temple kingdoms"
    "beforeInTime kingdoms temple"
    "\<forall> a b. beforeInTime a b \<longrightarrow> \<not> beforeInTime b a"
  shows "False"
  using assms by blast

lemma the_evangelists_can_agree_on_both_occurrences_without_determining_a_unique_chronological_order:
  fixes first second :: "'h"
    and bothOccurred templeFirst :: "'h \<Rightarrow> bool"
  assumes "bothOccurred first \<and> templeFirst first"
    "bothOccurred second \<and> \<not> templeFirst second"
  shows "\<not> (\<forall> h. bothOccurred h \<longrightarrow> templeFirst h) \<and> \<not> (\<forall> h. bothOccurred h \<longrightarrow> \<not> templeFirst h)"
  using assms by blast

lemma a_firm_rebuke_would_contradict_humility_if_every_such_rebuke_were_an_exercise_of_domination:
  fixes reply :: "'a"
    and humble imperious :: "'a \<Rightarrow> bool"
  assumes "humble reply"
    "\<forall> a. imperious a \<longrightarrow> \<not> humble a"
  shows "\<not> imperious reply"
  using assms by blast

lemma forbearance_of_personal_injury_and_rejection_of_an_appropriation_of_divine_honor_have_different_objects:
  fixes insult idolatry :: "'e"
    and personal divineHonor patient rebukes :: "'e \<Rightarrow> bool"
  assumes "personal insult \<and> \<not> divineHonor insult"
    "divineHonor idolatry"
    "\<forall> e. personal e \<longrightarrow> patient e"
    "\<forall> e. divineHonor e \<longrightarrow> rebukes e"
  shows "(patient insult \<and> rebukes idolatry) \<and> insult \<noteq> idolatry"
  using assms by auto

lemma the_geographical_objection_depends_on_reading_showing_all_kingdoms_as_seeing_every_kingdom_immediately:
  fixes mountain :: "'e"
    and shown seesAll :: "'e \<Rightarrow> bool"
  assumes "\<not> seesAll mountain"
    "\<forall> e. shown e \<longrightarrow> seesAll e"
  shows "\<not> shown mountain"
  using assms by blast

lemma an_indicated_direction_and_a_spoken_description_can_present_a_kingdom_beyond_the_actual_view:
  fixes distant :: "'k"
    and indicated described visible presented :: "'k \<Rightarrow> bool"
  assumes "indicated distant \<and> described distant"
    "\<not> visible distant"
    "\<forall> k. indicated k \<longrightarrow> described k \<longrightarrow> presented k"
  shows "(presented distant \<and> \<not> visible distant) \<and> \<not> (\<forall> k. presented k \<longrightarrow> visible k)"
  using assms by blast

end
