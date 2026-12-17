theory The_Form_Of_Absolution_And_The_Authority_Of_The_Keys
  imports Lombard_Separated_Spouses_Status_And_Vows_Arguments Lombard_Satisfaction_And_Confession_Arguments The_Acts_Of_Penance_Their_Signs_And_Their_Object
begin

lemma the_public_prayers_would_disprove_the_necessity_of_an_indicative_word_if_all_public_absolutions_were_sacramental:
  fixes compline :: "'c"
    and publicOffice indicative sacramental :: "'c \<Rightarrow> bool"
  assumes "publicOffice compline"
    "\<not> indicative compline"
    "\<forall> c. publicOffice c \<longrightarrow> sacramental c"
  shows "\<not> (\<forall> c. sacramental c \<longrightarrow> indicative c)"
  using assms by blast

lemma a_prayer_for_forgiveness_and_a_form_signifying_present_release_can_belong_to_the_same_rite_in_different_roles:
  fixes petition release :: "'w"
    and asks signifiesPresent prepares suitedAsForm :: "'w \<Rightarrow> bool"
  assumes "asks petition \<and> \<not> signifiesPresent petition"
    "\<forall> w. asks w \<longrightarrow> prepares w"
    "signifiesPresent release"
    "\<forall> w. suitedAsForm w \<longleftrightarrow> signifiesPresent w"
  shows "(prepares petition \<and> \<not> suitedAsForm petition) \<and> suitedAsForm release"
  using assms by blast

lemma the_necessity_of_priestly_supplication_would_make_the_form_itself_a_prayer_only_if_every_necessary_supplication_were_the_form:
  fixes rite :: "'r"
    and pardonObtained includesPrayer formIsPrayer :: "'r \<Rightarrow> bool"
  assumes "pardonObtained rite"
    "\<forall> r. pardonObtained r \<longrightarrow> includesPrayer r"
    "\<forall> r. includesPrayer r \<longrightarrow> formIsPrayer r"
  shows "formIsPrayer rite"
  using assms by blast

lemma leos_ministerial_order_and_a_prayer_before_absolution_allow_for_an_act_of_reconciliation_beyond_the_supplication:
  fixes prescription returnToCommunion prayer :: "'s"
    and purified assignsSatisfaction readmits prays :: "'s \<Rightarrow> bool"
  assumes "assignsSatisfaction prescription"
    "\<not> purified prescription"
    "purified returnToCommunion"
    "\<forall> t. purified t \<longrightarrow> readmits t"
    "\<forall> t. readmits t \<longrightarrow> purified t"
    "prays prayer \<and> \<not> readmits prayer"
  shows "(assignsSatisfaction prescription \<and> \<not> readmits prescription) \<and> (readmits returnToCommunion \<and> \<not> (\<forall> t. prays t \<longrightarrow> readmits t))"
proof -
  have h: "(assignsSatisfaction prescription \<and> \<not> readmits prescription) \<and> readmits returnToCommunion"
    by (rule leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy[where prescription=prescription and returnToCommunion=returnToCommunion and purified=purified and assignsSatisfaction=assignsSatisfaction and readmits=readmits, OF assms(1-5)])
  from h assms(6) show ?thesis by blast
qed

lemma identifying_every_absolution_with_inward_cleansing_by_ones_own_authority_would_reserve_the_act_to_god:
  fixes minister god :: "'a"
    and absolves cleansesOnOwnAuthority :: "'a \<Rightarrow> bool"
  assumes "minister \<noteq> god"
    "\<forall> a. absolves a \<longrightarrow> cleansesOnOwnAuthority a"
    "\<forall> a. cleansesOnOwnAuthority a \<longrightarrow> a = god"
  shows "\<not> absolves minister"
  using assms by blast

lemma the_authority_of_the_giver_and_the_ministry_of_the_speaker_allow_both_release_and_forgiveness_to_be_attributed_to_the_priest_in_a_qualified_sense:
  fixes god minister :: "'a"
    and bearsKeys commissionedInJohn ministeriallyReleases ministeriallyForgives sourceOfPower :: "'a \<Rightarrow> bool"
  assumes "minister \<noteq> god"
    "bearsKeys minister"
    "commissionedInJohn minister"
    "\<forall> a. bearsKeys a \<longrightarrow> ministeriallyReleases a"
    "\<forall> a. commissionedInJohn a \<longrightarrow> ministeriallyForgives a"
    "\<forall> a. sourceOfPower a \<longrightarrow> a = god"
  shows "(ministeriallyReleases minister \<and> ministeriallyForgives minister) \<and> \<not> sourceOfPower minister"
  using assms by metis

lemma transferring_the_prayer_form_of_an_apostolic_healing_to_every_commission_would_exclude_a_first_person_sacramental_form:
  fixes healing penance :: "'c"
    and apostolic firstPerson prayerOnly :: "'c \<Rightarrow> bool"
  assumes "apostolic healing \<and> prayerOnly healing"
    "apostolic penance"
    "\<forall> a b. apostolic a \<longrightarrow> apostolic b \<longrightarrow> prayerOnly a \<longrightarrow> prayerOnly b"
    "\<forall> a. prayerOnly a \<longrightarrow> \<not> firstPerson a"
  shows "\<not> firstPerson penance"
  using assms by blast

lemma peters_command_in_acts_three_refutes_a_universal_requirement_of_deprecatory_language_in_apostolic_healings:
  fixes episode :: "'e"
    and healing spokenInChristsName command prayerOnly :: "'e \<Rightarrow> bool"
  assumes "healing episode \<and> spokenInChristsName episode"
    "command episode"
    "\<forall> e. command e \<longrightarrow> \<not> prayerOnly e"
  shows "(spokenInChristsName episode \<and> \<not> prayerOnly episode) \<and> \<not> (\<forall> e. healing e \<longrightarrow> prayerOnly e)"
  using assms by blast

lemma a_merely_declarative_reading_would_require_private_revelation_if_every_truthful_declaration_reported_a_privately_known_pardon:
  fixes priest :: "'a"
    and justifiedReport knowsPardon specialRevelation :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. justifiedReport a \<longrightarrow> knowsPardon a"
    "\<forall> a. knowsPardon a \<longrightarrow> specialRevelation a"
    "\<not> specialRevelation priest"
  shows "\<not> justifiedReport priest"
  using assms by blast

lemma the_certainty_of_the_instituted_sign_allows_the_minister_to_act_without_private_revelation_while_the_recipient_can_obstruct_its_fruit:
  fixes restored blocked :: "'c"
    and repents persists condones mayReconcile commissioned specialRevelation fruitful :: "'c \<Rightarrow> bool"
  assumes "repents restored"
    "\<forall> c. repents c \<longrightarrow> \<not> persists c"
    "\<forall> c. condones c \<longrightarrow> persists c"
    "\<forall> c. repents c \<longrightarrow> mayReconcile c"
    "commissioned restored \<and> commissioned blocked"
    "\<not> specialRevelation restored"
    "\<not> fruitful blocked"
  shows "(mayReconcile restored \<and> \<not> condones restored) \<and> \<not> (\<forall> c. commissioned c \<longrightarrow> specialRevelation c) \<and> \<not> (\<forall> c. commissioned c \<longrightarrow> fruitful c)"
proof -
  have h: "mayReconcile restored \<and> \<not> condones restored"
    by (rule a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance[where restored=restored and repents=repents and persists=persists and condones=condones and mayReconcile=mayReconcile, OF assms(1-4)])
  from h assms(5-7) show ?thesis by blast
qed

lemma the_authorization_to_speak_in_the_first_person_in_baptism_can_be_extended_by_the_corresponding_commission_to_loose:
  fixes baptism penance :: "'r"
    and entrusted firstPersonForm :: "'r \<Rightarrow> bool"
  assumes "entrusted baptism \<and> firstPersonForm baptism"
    "entrusted penance"
    "\<forall> r. entrusted baptism \<longrightarrow> firstPersonForm baptism \<longrightarrow> entrusted r \<longrightarrow> firstPersonForm r"
  shows "firstPersonForm penance"
  using assms by blast

lemma words_of_release_are_suited_to_the_removal_of_a_bond_while_the_words_for_use_or_consecration_of_matter_answer_different_acts:
  fixes absolution :: "'w"
    and release :: "'f"
    and signifies :: "'w \<Rightarrow> 'f \<Rightarrow> bool"
    and effected :: "'f \<Rightarrow> bool"
    and suited :: "'w \<Rightarrow> bool"
    and consecratesMaterial :: "'w \<Rightarrow> bool"
  assumes "signifies absolution release"
    "effected release"
    "\<forall> w f. signifies w f \<longrightarrow> effected f \<longrightarrow> suited w"
    "\<not> consecratesMaterial absolution"
  shows "suited absolution \<and> \<not> (\<forall> w. suited w \<longrightarrow> consecratesMaterial w)"
proof -
  have h: "suited absolution"
    by (rule words_signifying_judicial_release_fit_a_sacrament_ordered_to_remission[where absolutionFormula=absolution and release=release and signifies=signifies and bringsAbout=effected and suitedAsForm=suited, OF assms(1-3)])
  from h assms(4) show ?thesis by blast
qed

end
