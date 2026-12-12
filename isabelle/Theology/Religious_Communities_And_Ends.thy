theory Religious_Communities_And_Ends
  imports Works_Of_The_Religious
begin

lemma one_common_end_of_charity_can_be_pursued_through_distinct_works:
  fixes work :: "'c \<Rightarrow> 'a"
    and ultimateEnd :: "'c \<Rightarrow> 'e"
    and first second :: "'c"
  assumes "work first \<noteq> work second"
    "ultimateEnd first = ultimateEnd second"
  shows "\<not> (\<forall> x y. ultimateEnd x = ultimateEnd y \<longrightarrow> work x = work y)"
  using assms by blast

lemma the_love_of_neighbor_can_supply_an_end_for_an_active_religious_community:
  fixes helpsNeighbor workOfCharity admissibleAim :: "'a \<Rightarrow> bool"
    and hospitality :: "'a"
  assumes "helpsNeighbor hospitality"
    "\<forall> a. helpsNeighbor a \<longrightarrow> workOfCharity a"
    "\<forall> a. workOfCharity a \<longrightarrow> admissibleAim a"
  shows "admissibleAim hospitality"
  using assms by blast

lemma the_historical_argument_for_a_protective_office_turns_on_its_end:
  fixes protectsVulnerable servesNeighbor privateGain :: "'a \<Rightarrow> bool"
    and office :: "'a"
  assumes "protectsVulnerable office"
    "\<forall> a. protectsVulnerable a \<longrightarrow> servesNeighbor a"
    "\<not> privateGain office"
  shows "\<exists> a. servesNeighbor a \<and> \<not> privateGain a"
  using assms by blast

lemma preaching_can_fit_an_institution_ordered_to_the_spiritual_good_of_others:
  fixes teachesSavingTruth servesNeighbor admissibleAim :: "'a \<Rightarrow> bool"
    and preaching :: "'a"
  assumes "teachesSavingTruth preaching"
    "\<forall> a. teachesSavingTruth a \<longrightarrow> servesNeighbor a"
    "\<forall> a. servesNeighbor a \<longrightarrow> admissibleAim a"
  shows "admissibleAim preaching"
  using assms by blast

lemma study_can_support_both_contemplation_and_public_teaching:
  fixes clarifiesTruth equipsTeacher aidsContemplation aidsPreaching :: "'a \<Rightarrow> bool"
    and study :: "'a"
  assumes "clarifiesTruth study"
    "equipsTeacher study"
    "\<forall> a. clarifiesTruth a \<longrightarrow> aidsContemplation a"
    "\<forall> a. equipsTeacher a \<longrightarrow> aidsPreaching a"
  shows "aidsContemplation study \<and> aidsPreaching study"
  using assms by blast

lemma sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor:
  fixes considersTruth communicatesTruth :: "'a \<Rightarrow> bool"
    and solitary teacher :: "'a"
  assumes "considersTruth solitary \<and> \<not> communicatesTruth solitary"
    "considersTruth teacher \<and> communicatesTruth teacher"
  shows "(\<exists> a. considersTruth a \<and> communicatesTruth a) \<and> \<not> (\<forall> a. considersTruth a \<longrightarrow> communicatesTruth a)"
  using assms by blast

lemma renunciation_of_private_ownership_can_coexist_with_goods_held_for_common_needs:
  fixes heldInCommon privatelyHeld distributedByNeed :: "'g \<Rightarrow> bool"
    and fund :: "'g"
  assumes "heldInCommon fund"
    "distributedByNeed fund"
    "\<not> privatelyHeld fund"
  shows "\<exists> g. heldInCommon g \<and> distributedByNeed g \<and> \<not> privatelyHeld g"
  using assms by blast

lemma solitude_as_an_instrument_can_presuppose_training_in_community:
  fixes readyForSolitude communallyTrained speciallyGifted :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "\<forall> p. readyForSolitude p \<longrightarrow> communallyTrained p \<or> speciallyGifted p"
    "\<not> communallyTrained beginner"
    "\<not> speciallyGifted beginner"
  shows "\<not> readyForSolitude beginner"
  using assms by blast

end
