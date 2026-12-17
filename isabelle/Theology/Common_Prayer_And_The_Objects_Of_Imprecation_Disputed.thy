theory Common_Prayer_And_The_Objects_Of_Imprecation_Disputed
  imports Intercessors_And_Conditional_Requests_For_Temporal_Goods_Disputed
begin

lemma the_objection_reads_the_plural_us_as_if_it_limited_each_speaker_to_himself:
  fixes representedByUs :: "'p \<Rightarrow> bool"
    and speaker other :: "'p"
  assumes "representedByUs other"
    "other \<noteq> speaker"
  shows "\<not> (\<forall> p. representedByUs p \<longrightarrow> p = speaker)"
  using assms by blast

lemma a_condition_for_unfailing_receipt_becomes_a_prohibition_on_intercession_only_if_its_scope_is_extended:
  fixes forOneself assuredReceipt permissible :: "'a \<Rightarrow> bool"
    and intercession :: "'a"
  assumes "\<not> forOneself intercession"
    "\<forall> a. assuredReceipt a \<longrightarrow> forOneself a"
    "\<forall> a. permissible a \<longrightarrow> assuredReceipt a"
  shows "\<not> permissible intercession"
  using assms by blast

lemma the_objection_from_jeremiah_marks_off_two_classes_only_by_generalizing_a_specific_prohibition:
  fixes sinner justPerson oughtPrayFor :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. sinner p \<or> justPerson p"
    "\<forall> p. sinner p \<longrightarrow> \<not> oughtPrayFor p"
    "\<forall> p. justPerson p \<longrightarrow> \<not> oughtPrayFor p"
  shows "\<forall> p. \<not> oughtPrayFor p"
  using assms by blast

lemma james_directs_members_of_the_community_to_pray_for_one_another:
  fixes fellowMember mayPrayFor :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "fellowMember neighbor"
    "\<forall> p. fellowMember p \<longrightarrow> mayPrayFor p"
  shows "mayPrayFor neighbor"
  using assms by blast

lemma cyprians_reading_of_our_and_us_includes_another_member_in_one_persons_prayer:
  fixes community represented :: "'p \<Rightarrow> bool"
    and speaker neighbor :: "'p"
  assumes "community neighbor"
    "\<forall> p. community p \<longrightarrow> represented p"
    "neighbor \<noteq> speaker"
  shows "\<exists> p. represented p \<and> p \<noteq> speaker"
  using assms by blast

lemma a_charitable_intercession_can_merit_for_the_person_praying_when_its_requested_effect_is_blocked_for_another:
  fixes fromCharity beneficiaryImpeded meritsForPetitioner obtainsForBeneficiary :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "fromCharity prayer"
    "beneficiaryImpeded prayer"
    "\<forall> a. fromCharity a \<longrightarrow> meritsForPetitioner a"
    "\<forall> a. beneficiaryImpeded a \<longrightarrow> \<not> obtainsForBeneficiary a"
  shows "meritsForPetitioner prayer \<and> \<not> obtainsForBeneficiary prayer"
  using assms by blast

lemma the_inability_to_identify_the_final_state_of_a_living_person_defeats_a_rule_of_exclusion_based_on_knowing_it:
  fixes living knownFinallyRejected warrantedToWithhold :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "living person"
    "\<forall> p. living p \<longrightarrow> \<not> knownFinallyRejected p"
    "\<forall> p. warrantedToWithhold p \<longrightarrow> knownFinallyRejected p"
  shows "\<not> warrantedToWithhold person"
  using assms by blast

lemma an_imprecatory_psalm_is_a_general_rule_for_action_only_under_a_particular_reading_of_its_speech:
  fixes soundsImprecatory instructsToImitate :: "'t \<Rightarrow> bool"
    and psalm :: "'t"
  assumes "soundsImprecatory psalm"
    "\<forall> t. soundsImprecatory t \<longrightarrow> instructsToImitate t"
  shows "instructsToImitate psalm"
  using assms by blast

lemma the_apocalypse_objection_construes_the_martyrs_appeal_as_desire_for_the_enemys_harm_as_such:
  fixes requestsVindication desiresHarmAsSuch :: "'a \<Rightarrow> bool"
    and martyrsPrayer :: "'a"
  assumes "requestsVindication martyrsPrayer"
    "\<forall> a. requestsVindication a \<longrightarrow> desiresHarmAsSuch a"
  shows "desiresHarmAsSuch martyrsPrayer"
  using assms by blast

lemma the_objection_about_consistency_assumes_that_opposition_to_a_wrong_and_concern_for_a_person_have_incompatible_ends:
  fixes opposesWrong praysForGood :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "opposesWrong agent"
    "\<forall> p. opposesWrong p \<longrightarrow> \<not> praysForGood p"
  shows "\<not> praysForGood agent"
  using assms by blast

lemma the_matthean_precept_extends_prayer_to_the_person_who_persecutes:
  fixes persecutes commandedToPrayFor :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "persecutes neighbor"
    "\<forall> p. persecutes p \<longrightarrow> commandedToPrayFor p"
  shows "\<exists> p. persecutes p \<and> commandedToPrayFor p"
  using assms by blast

lemma the_prophetic_reading_of_an_imprecation_already_prevents_grammatical_form_from_deciding_its_moral_intention:
  fixes imprecatoryForm predicts expressesPersonalHostility :: "'t \<Rightarrow> bool"
    and propheticText :: "'t"
  assumes "imprecatoryForm propheticText"
    "predicts propheticText"
    "\<not> expressesPersonalHostility propheticText"
  shows "(\<exists> t. imprecatoryForm t \<and> predicts t) \<and> \<not> (\<forall> t. imprecatoryForm t \<longrightarrow> expressesPersonalHostility t)"
  using assms by blast

lemma rejoicing_in_justice_accomplished_is_distinguishable_from_delighting_in_anothers_suffering:
  fixes rejoicesIn :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and martyr :: "'p"
    and justice suffering :: "'g"
  assumes "rejoicesIn martyr justice"
    "\<not> rejoicesIn martyr suffering"
  shows "justice \<noteq> suffering"
  using assms by metis

lemma opposition_to_wrong_and_intercession_can_share_the_end_of_the_persons_correction:
  fixes intendedEnd :: "'a \<Rightarrow> 'g"
    and response intercession :: "'a"
    and correction :: "'g"
  assumes "intendedEnd response = correction"
    "intendedEnd intercession = correction"
  shows "intendedEnd response = intendedEnd intercession"
  using assms by metis

end
