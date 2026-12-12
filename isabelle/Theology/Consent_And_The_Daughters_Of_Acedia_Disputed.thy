theory Consent_And_The_Daughters_Of_Acedia_Disputed
  imports Sorrow_And_The_Divine_Good_Disputed
begin

lemma the_argument_from_the_decalogue_requires_excluding_every_moral_reading_of_its_precepts:
  fixes mortal :: "'a \<Rightarrow> bool"
    and opposes :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and sorrow :: "'a"
  assumes "\<forall> a. mortal a \<longrightarrow> (\<exists> c. opposes a c)"
    "\<forall> c. \<not> opposes sorrow c"
  shows "\<not> mortal sorrow"
  using assms by blast

lemma a_counsel_left_unfulfilled_furnishes_the_objection_with_a_case_of_external_omission:
  fixes atLeastAsGrave :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and mortal :: "'a \<Rightarrow> bool"
    and omission reluctance :: "'a"
  assumes "\<not> mortal omission"
    "atLeastAsGrave omission reluctance"
    "\<forall> a b. atLeastAsGrave a b \<longrightarrow> mortal b \<longrightarrow> mortal a"
  shows "\<not> mortal reluctance"
  using assms by blast

lemma cassians_account_of_the_hermit_can_exclude_mortal_fault_whenever_the_episode_is_attributed_to_a_perfect_person:
  fixes perfect :: "'p \<Rightarrow> bool"
    and experiences :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and mortal :: "'e \<Rightarrow> bool"
    and hermit :: "'p"
    and episode :: "'e"
  assumes "perfect hermit"
    "experiences hermit episode"
    "\<forall> p e. perfect p \<longrightarrow> experiences p e \<longrightarrow> \<not> mortal e"
  shows "\<not> mortal episode"
  using assms by blast

lemma the_contrast_in_second_corinthians_supplies_the_opposing_argument_about_the_issue_of_worldly_sorrow:
  fixes worldly worksDeath :: "'a \<Rightarrow> bool"
    and acedia :: "'a"
  assumes "\<forall> a. worldly a \<longrightarrow> worksDeath a"
    "worldly acedia"
  shows "worksDeath acedia"
  using assms by blast

lemma spiritual_sorrow_can_conflict_with_the_moral_rest_prescribed_by_the_sabbath_commandment:
  fixes prescribesRest conflictsWithAcedia :: "'c \<Rightarrow> bool"
    and sabbath :: "'c"
  assumes "prescribesRest sabbath"
    "\<forall> c. prescribesRest c \<longrightarrow> conflictsWithAcedia c"
  shows "\<exists> c. conflictsWithAcedia c"
  using assms by blast

lemma sorrow_over_being_pressed_to_perform_an_unowed_work_does_not_by_itself_specify_sorrow_over_the_divine_good:
  fixes resentsPressure concernsDivineGood acediaProper :: "'a \<Rightarrow> bool"
    and resistance :: "'a"
  assumes "resentsPressure resistance"
    "\<not> concernsDivineGood resistance"
    "\<forall> a. acediaProper a \<longrightarrow> concernsDivineGood a"
  shows "resentsPressure resistance \<and> \<not> acediaProper resistance"
  using assms by blast

lemma a_saints_incomplete_movement_of_sorrow_falls_short_of_the_refusal_that_requires_consent:
  fixes reluctant consents complete :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "reluctant movement"
    "\<not> consents movement"
    "\<forall> a. complete a \<longrightarrow> consents a"
  shows "reluctant movement \<and> \<not> complete movement"
  using assms by (rule the_first_movement_of_reluctance_can_lack_consent)

lemma the_objection_from_inaction_requires_acedia_to_inhibit_every_act_including_the_means_of_escape:
  fixes capital :: "'v \<Rightarrow> bool"
    and moves :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and acedia :: "'v"
  assumes "\<forall> v. capital v \<longrightarrow> (\<exists> a. moves v a)"
    "\<forall> a. \<not> moves acedia a"
  shows "\<not> capital acedia"
  using assms by blast

lemma an_alternative_source_for_rancor_excludes_a_second_one_only_under_an_exclusivity_premise:
  fixes produces :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy acedia rancor :: "'v"
  assumes "envy \<noteq> acedia"
    "produces envy rancor"
    "\<forall> x y z. produces x z \<longrightarrow> produces y z \<longrightarrow> x = y"
  shows "\<not> produces acedia rancor"
  using assms by blast

lemma different_names_in_isidores_and_gregorys_lists_do_not_yield_identical_lists_by_literal_membership:
  fixes gregory isidore :: "'n \<Rightarrow> bool"
    and sleepiness :: "'n"
  assumes "isidore sleepiness"
    "\<not> gregory sleepiness"
  shows "\<not> (\<forall> n. isidore n \<longleftrightarrow> gregory n)"
  using assms by blast

lemma gregorys_account_provides_an_instance_of_a_capital_vice_with_derivative_faults:
  fixes classifiedCapital :: "'v \<Rightarrow> bool"
    and offspring :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and acedia despair :: "'v"
  assumes "classifiedCapital acedia"
    "offspring acedia despair"
  shows "\<exists> v. classifiedCapital v \<and> (\<exists> f. offspring v f)"
  using assms by blast

lemma withdrawal_from_one_practice_can_be_the_end_that_moves_another_act:
  fixes weighsDown :: "'v \<Rightarrow> bool"
    and seeksEscape :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and motivates :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and acedia :: "'v"
    and otherAct :: "'a"
  assumes "weighsDown acedia"
    "seeksEscape otherAct acedia"
    "\<forall> v a. weighsDown v \<longrightarrow> seeksEscape a v \<longrightarrow> motivates v a"
  shows "\<exists> a. motivates acedia a"
  using assms by (rule avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault)

datatype daughter_of_acedia = DaughterDespair | DaughterPusillanimity | DaughterTorpor | DaughterRancor | DaughterMalice | DaughterWandering

datatype response_to_acedia = ResponseWithdrawFromEnd | ResponseWithdrawFromCounsel | ResponseNeglectPrecept | ResponseResentAdviser | ResponseRejectSpiritualGood | ResponseTurnToUnlawfulDiversion

fun classify_acedia_response :: "response_to_acedia \<Rightarrow> daughter_of_acedia" where
  "classify_acedia_response ResponseWithdrawFromEnd = DaughterDespair" |
  "classify_acedia_response ResponseWithdrawFromCounsel = DaughterPusillanimity" |
  "classify_acedia_response ResponseNeglectPrecept = DaughterTorpor" |
  "classify_acedia_response ResponseResentAdviser = DaughterRancor" |
  "classify_acedia_response ResponseRejectSpiritualGood = DaughterMalice" |
  "classify_acedia_response ResponseTurnToUnlawfulDiversion = DaughterWandering"

fun characteristic_acedia_response :: "daughter_of_acedia \<Rightarrow> response_to_acedia" where
  "characteristic_acedia_response DaughterDespair = ResponseWithdrawFromEnd" |
  "characteristic_acedia_response DaughterPusillanimity = ResponseWithdrawFromCounsel" |
  "characteristic_acedia_response DaughterTorpor = ResponseNeglectPrecept" |
  "characteristic_acedia_response DaughterRancor = ResponseResentAdviser" |
  "characteristic_acedia_response DaughterMalice = ResponseRejectSpiritualGood" |
  "characteristic_acedia_response DaughterWandering = ResponseTurnToUnlawfulDiversion"

lemma the_six_daughters_of_acedia_are_distinguished_by_the_response_and_its_object:
  "(\<forall>d. classify_acedia_response (characteristic_acedia_response d) = d) \<and>
    (\<forall>r. characteristic_acedia_response (classify_acedia_response r) = r)"
proof
  show "\<forall>d. classify_acedia_response (characteristic_acedia_response d) = d"
    by (rule allI; rename_tac d; case_tac d) simp_all
  show "\<forall>r. characteristic_acedia_response (classify_acedia_response r) = r"
    by (rule allI; rename_tac r; case_tac r) simp_all
qed

datatype isidorian_manifestation = IsidoreBitterness | IsidoreIdleness | IsidoreDrowsiness | IsidoreMentalIntrusiveness | IsidoreCuriosity | IsidoreLoquacity | IsidoreBodilyRestlessness | IsidoreInstability

fun group_isidorian_manifestation :: "isidorian_manifestation \<Rightarrow> daughter_of_acedia" where
  "group_isidorian_manifestation IsidoreBitterness = DaughterRancor" |
  "group_isidorian_manifestation IsidoreIdleness = DaughterTorpor" |
  "group_isidorian_manifestation IsidoreDrowsiness = DaughterTorpor" |
  "group_isidorian_manifestation IsidoreMentalIntrusiveness = DaughterWandering" |
  "group_isidorian_manifestation IsidoreCuriosity = DaughterWandering" |
  "group_isidorian_manifestation IsidoreLoquacity = DaughterWandering" |
  "group_isidorian_manifestation IsidoreBodilyRestlessness = DaughterWandering" |
  "group_isidorian_manifestation IsidoreInstability = DaughterWandering"

lemma isidores_finer_names_can_share_a_gregorian_category_while_remaining_distinct_manifestations:
  "(\<forall>x. group_isidorian_manifestation x = DaughterRancor \<or>
     group_isidorian_manifestation x = DaughterTorpor \<or> group_isidorian_manifestation x = DaughterWandering) \<and>
    (IsidoreIdleness \<noteq> IsidoreDrowsiness \<and> group_isidorian_manifestation IsidoreIdleness = group_isidorian_manifestation IsidoreDrowsiness)"
proof
  show "\<forall>x. group_isidorian_manifestation x = DaughterRancor \<or> group_isidorian_manifestation x = DaughterTorpor \<or> group_isidorian_manifestation x = DaughterWandering"
    by (rule allI; rename_tac x; case_tac x) simp_all
  show "IsidoreIdleness \<noteq> IsidoreDrowsiness \<and> group_isidorian_manifestation IsidoreIdleness = group_isidorian_manifestation IsidoreDrowsiness" by simp
qed

end
