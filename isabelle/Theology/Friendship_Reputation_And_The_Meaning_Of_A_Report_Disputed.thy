theory Friendship_Reputation_And_The_Meaning_Of_A_Report_Disputed
  imports The_Gravity_Of_Speech_And_The_Hearers_Duty_Disputed Justice_And_Talebearing
begin

lemma isidores_description_of_a_shared_manner_of_speaking_does_not_yet_determine_a_common_end:
  fixes sameMode :: "'a \<Rightarrow> bool"
    and aim :: "'a \<Rightarrow> 'e"
    and one other :: "'a"
  assumes "sameMode one"
    "sameMode other"
    "aim one \<noteq> aim other"
  shows "sameMode one \<and> sameMode other \<and> one \<noteq> other"
  using assms by metis

lemma the_pairing_in_leviticus_needs_a_lexical_identity_premise_to_yield_the_objectors_conclusion:
  fixes criminator whisperer detractor :: "'w"
  assumes "criminator = whisperer"
    "criminator = detractor"
  shows "whisperer = detractor"
  using assms by metis

lemma sharing_a_description_as_double_tongued_does_not_establish_that_two_kinds_of_speech_are_identical:
  fixes calledDoubleTongued :: "'k \<Rightarrow> bool"
    and one other :: "'k"
  assumes "calledDoubleTongued one"
    "calledDoubleTongued other"
    "one \<noteq> other"
  shows "\<not> (\<forall> x y. calledDoubleTongued x \<longrightarrow> calledDoubleTongued y \<longrightarrow> x = y)"
  using assms by blast

lemma the_gloss_on_romans_distinguishes_the_intended_goods_of_friendship_and_good_name:
  fixes intendedLoss :: "'a \<Rightarrow> 'g"
    and talebearing detraction :: "'a"
    and friendship reputation :: "'g"
  assumes "intendedLoss talebearing = friendship"
    "intendedLoss detraction = reputation"
    "friendship \<noteq> reputation"
  shows "talebearing \<noteq> detraction"
  using assms by (rule breaking_a_friendship_has_a_different_formal_end_from_damaging_a_reputation)

lemma what_a_hearer_dislikes_can_be_a_good_deed_under_a_different_description:
  fixes goodInItself displeasesHearer :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "goodInItself deed"
    "displeasesHearer deed"
  shows "\<not> (\<forall> a. displeasesHearer a \<longrightarrow> \<not> goodInItself a)"
  using assms by blast

lemma the_public_charge_in_aquinass_reading_of_leviticus_differs_from_the_report_made_in_a_subjects_absence:
  fixes publiclyAddressesSubject :: "'a \<Rightarrow> bool"
    and accusation privateReport :: "'a"
  assumes "publiclyAddressesSubject accusation"
    "\<not> publiclyAddressesSubject privateReport"
  shows "accusation \<noteq> privateReport"
  using assms by metis

lemma the_peace_affronted_in_sirach_is_a_relation_between_two_people:
  fixes friends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "\<forall> p q. friends p q \<longrightarrow> friends q p"
    "\<not> friends first second"
  shows "\<not> friends second first"
  using assms by blast

lemma the_first_comparison_ranks_the_content_spoken_about_rather_than_the_good_at_which_the_speech_is_aimed:
  fixes materialGravity gravity :: "'a \<Rightarrow> nat"
    and detraction talebearing :: "'a"
  assumes "materialGravity talebearing < materialGravity detraction"
    "\<forall> a b. materialGravity a < materialGravity b \<longrightarrow> gravity a < gravity b"
  shows "gravity talebearing < gravity detraction"
  using assms by blast

lemma the_objection_about_many_lost_friends_relies_on_reputational_loss_settling_subsequent_friendship:
  fixes losesStanding losesManyFriends :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "losesStanding person"
    "\<forall> p. losesStanding p \<longrightarrow> losesManyFriends p"
  shows "losesManyFriends person"
  using assms by blast

lemma the_appeal_to_james_connects_speech_against_a_brother_to_dishonor_of_the_lawgiver:
  fixes speaksAgainstBrother disregardsLaw dishonorsLawgiver :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "speaksAgainstBrother remark"
    "\<forall> a. speaksAgainstBrother a \<longrightarrow> disregardsLaw a"
    "\<forall> a. disregardsLaw a \<longrightarrow> dishonorsLawgiver a"
  shows "dishonorsLawgiver remark"
  using assms by blast

lemma sirachs_judgment_against_the_double_tongued_names_hatred_and_enmity_as_consequences:
  fixes sowsDiscord damagesFriendship :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "sowsDiscord speech"
    "\<forall> a. sowsDiscord a \<longrightarrow> damagesFriendship a"
  shows "damagesFriendship speech"
  using assms by blast

lemma the_comparison_by_intended_loss_can_differ_from_a_comparison_by_the_harshness_of_the_words:
  fixes target :: "'a \<Rightarrow> 'g"
    and better :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and division detraction :: "'a"
  assumes "better (target division) (target detraction)"
    "\<forall> a b. better (target a) (target b) \<longrightarrow> graver a b"
  shows "graver division detraction"
  using assms by (rule a_higher_estimate_of_friendship_underlies_the_comparison_of_verbal_faults)

lemma a_disposition_toward_friendship_can_exist_without_the_friendship_it_disposes_a_person_to:
  fixes goodRepute currentlyFriends :: "'p \<Rightarrow> bool"
    and newlyKnown :: "'p"
  assumes "goodRepute newlyKnown"
    "\<not> currentlyFriends newlyKnown"
  shows "\<not> (\<forall> p. goodRepute p \<longrightarrow> currentlyFriends p)"
  using assms by blast

lemma the_command_to_love_supplies_the_relation_between_injury_to_a_friendship_and_injury_to_the_law:
  fixes seeksDivision opposesNeighborLove violatesCommand :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "seeksDivision speech"
    "\<forall> a. seeksDivision a \<longrightarrow> opposesNeighborLove a"
    "\<forall> a. opposesNeighborLove a \<longrightarrow> violatesCommand a"
  shows "violatesCommand speech"
  using assms by blast

end
