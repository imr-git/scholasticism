theory Offices_Kinship_And_Generation_Disputed
  imports Personal_Participation_And_Nearness_Disputed
begin

lemma the_friend_closer_than_a_brother_disproves_a_universal_priority_from_kinship_alone:
  fixes relative chosenFriend :: "'p \<Rightarrow> bool"
    and closer :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and brother companion :: "'p"
  assumes "relative brother"
    "chosenFriend companion"
    "closer companion brother"
    "\<forall> x y. closer x y \<longrightarrow> \<not> closer y x"
  shows "\<not> (\<forall> x y. relative x \<longrightarrow> chosenFriend y \<longrightarrow> closer x y)"
  using assms by blast

lemma ambroses_love_of_those_begotten_in_the_gospel_counts_against_a_strict_priority_for_all_natural_offspring:
  fixes spiritualChild naturalChild :: "'p \<Rightarrow> bool"
    and strictlyPreferred :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and disciple child :: "'p"
  assumes "spiritualChild disciple"
    "naturalChild child"
    "\<not> strictlyPreferred child disciple"
  shows "\<not> (\<forall> a b. naturalChild a \<longrightarrow> spiritualChild b \<longrightarrow> strictlyPreferred a b)"
  using assms by blast

lemma a_counterexample_from_obedience_blocks_an_unrestricted_precedence_of_the_family_office:
  fixes precedes :: "'taskOffice \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and parent publicOfficer :: "'p"
    and office :: "'taskOffice"
  assumes "precedes office publicOfficer parent"
    "\<forall> taskOffice x y. precedes taskOffice x y \<longrightarrow> \<not> precedes taskOffice y x"
  shows "\<not> (\<forall> taskOffice. precedes taskOffice parent publicOfficer)"
  using assms by blast

lemma the_specific_command_about_parents_in_exodus_gives_a_special_case_of_honor_within_kinship:
  fixes parent naturalKin owedHonor :: "'p \<Rightarrow> bool"
    and ancestor :: "'p"
  assumes "parent ancestor"
    "\<forall> p. parent p \<longrightarrow> naturalKin p"
    "\<forall> p. parent p \<longrightarrow> owedHonor p"
  shows "\<exists> p. naturalKin p \<and> owedHonor p"
  using assms by blast

lemma choice_in_common_undertakings_and_stability_of_natural_origin_can_determine_different_priorities:
  fixes priorIn :: "'taskOffice \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative companion :: "'p"
    and necessities undertakings :: "'taskOffice"
  assumes "priorIn necessities relative companion"
    "priorIn undertakings companion relative"
    "\<forall> taskOffice p q. priorIn taskOffice p q \<longrightarrow> \<not> priorIn taskOffice q p"
  shows "necessities \<noteq> undertakings"
  using assms by (rule the_office_of_a_relationship_can_change_which_claim_is_prior)

lemma ambroses_pastoral_instruction_and_material_provision_for_ones_children_are_distinct_offices:
  fixes priorIn :: "'taskOffice \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and child disciple :: "'p"
    and provision instruction :: "'taskOffice"
  assumes "priorIn provision child disciple"
    "priorIn instruction disciple child"
    "\<forall> taskOffice p q. priorIn taskOffice p q \<longrightarrow> \<not> priorIn taskOffice q p"
  shows "provision \<noteq> instruction"
  using assms by (rule the_office_of_a_relationship_can_change_which_claim_is_prior)

lemma a_priority_of_obedience_in_an_office_does_not_extend_to_every_relation:
  fixes beforeIn :: "'taskOffice \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and officer parent :: "'p"
    and official family :: "'taskOffice"
  assumes "beforeIn official officer parent"
    "\<not> beforeIn family officer parent"
  shows "beforeIn official officer parent \<and> \<not> (\<forall> taskOffice. beforeIn taskOffice officer parent)"
  using assms by blast

lemma pauls_direction_about_laying_up_for_children_yields_the_objections_priority_only_if_provision_is_the_measure:
  fixes priorInProvision priorInLove :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and child parent :: "'p"
  assumes "priorInProvision child parent"
    "\<forall> x y. priorInProvision x y \<longrightarrow> priorInLove x y"
  shows "priorInLove child parent"
  using assms by blast

lemma the_objection_from_grace_perfecting_nature_applies_its_preservation_rule_to_parental_affection:
  fixes naturallyStronger strongerByCharity :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and parental filial :: "'l"
  assumes "naturallyStronger parental filial"
    "\<forall> x y. naturallyStronger x y \<longrightarrow> strongerByCharity x y"
  shows "strongerByCharity parental filial"
  using assms by blast

lemma the_objection_from_divine_parenthood_transfers_a_comparison_of_two_directions_of_love:
  fixes lovesMoreThanIsLoved :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and imitates :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and divine human parent child :: "'p"
  assumes "lovesMoreThanIsLoved divine human"
    "imitates parent child divine human"
    "\<forall> a b x y. imitates a b x y \<longrightarrow> lovesMoreThanIsLoved x y \<longrightarrow> lovesMoreThanIsLoved a b"
  shows "lovesMoreThanIsLoved parent child"
  using assms by blast

lemma ambroses_sequence_places_parents_between_god_and_their_children:
  fixes prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and god parent child :: "'p"
  assumes "prior god parent"
    "prior parent child"
    "\<forall> a b c. prior a b \<longrightarrow> prior b c \<longrightarrow> prior a c"
  shows "prior god child \<and> prior parent child"
  using assms by blast

lemma honor_due_to_an_origin_and_provision_due_to_its_recipient_run_in_opposite_directions:
  fixes owesHonor owesProvision :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and isParent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and adult child :: "'p"
  assumes "isParent adult child"
    "\<forall> p c. isParent p c \<longrightarrow> owesHonor c p"
    "\<forall> p c. isParent p c \<longrightarrow> owesProvision p c"
  shows "owesHonor child adult \<and> owesProvision adult child"
  using assms by blast

lemma natural_affection_in_a_parent_and_recognition_of_an_origin_in_a_child_have_different_grounds:
  fixes childOf closerAsOwn honoredAsOrigin :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and child parent :: "'p"
  assumes "childOf child parent"
    "\<forall> c p. childOf c p \<longrightarrow> closerAsOwn p c"
    "\<forall> c p. childOf c p \<longrightarrow> honoredAsOrigin c p"
  shows "closerAsOwn parent child \<and> honoredAsOrigin child parent"
  using assms by blast

lemma urgent_need_and_a_received_benefit_can_make_provision_by_a_child_due_to_a_parent:
  fixes receivedFrom mustProvide :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and inNeed :: "'p \<Rightarrow> bool"
    and child parent :: "'p"
  assumes "receivedFrom child parent"
    "inNeed parent"
    "\<forall> c p. receivedFrom c p \<longrightarrow> inNeed p \<longrightarrow> mustProvide c p"
  shows "mustProvide child parent"
  using assms by blast

lemma the_objection_from_bodily_origin_needs_an_account_of_what_either_parent_contributes:
  fixes suppliesBody createsSoul isFatherOf contributesMore owedMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mother father god child :: "'p"
  assumes "suppliesBody mother child"
    "createsSoul god child"
    "isFatherOf father child"
    "\<forall> m f g c. suppliesBody m c \<longrightarrow> isFatherOf f c \<longrightarrow> createsSoul g c \<longrightarrow> contributesMore m f"
    "\<forall> p q. contributesMore p q \<longrightarrow> owedMore p q"
  shows "owedMore mother father"
  using assms by blast

lemma the_objection_from_maternal_attachment_presupposes_that_love_should_track_received_love:
  fixes greaterAttachment owedGreaterReturn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mother father :: "'p"
  assumes "greaterAttachment mother father"
    "\<forall> p q. greaterAttachment p q \<longrightarrow> owedGreaterReturn p q"
  shows "owedGreaterReturn mother father"
  using assms by blast

lemma the_objection_from_maternal_labor_uses_gratitude_as_its_measure_of_love:
  fixes laboredMore greaterClaimInGratitude :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mother father :: "'p"
  assumes "laboredMore mother father"
    "\<forall> p q. laboredMore p q \<longrightarrow> greaterClaimInGratitude p q"
  shows "greaterClaimInGratitude mother father"
  using assms by blast

lemma jeromes_order_of_mention_for_the_two_parents_yields_a_ranking_under_the_argumentative_reading:
  fixes mentionedBefore rankedBefore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and father mother :: "'p"
  assumes "mentionedBefore father mother"
    "\<forall> x y. mentionedBefore x y \<longrightarrow> rankedBefore x y"
  shows "rankedBefore father mother"
  using assms by blast

lemma preparing_matter_to_receive_a_rational_soul_is_distinct_from_creating_the_soul_in_aquinass_historical_account:
  fixes disposesMatter createsRationalSoul :: "'p \<Rightarrow> bool"
    and paternalPower :: "'p"
  assumes "disposesMatter paternalPower"
    "\<not> createsRationalSoul paternalPower"
  shows "\<not> (\<forall> p. disposesMatter p \<longrightarrow> createsRationalSoul p)"
  using assms by blast

lemma being_loved_and_being_generated_supply_two_different_reasons_for_friendship:
  fixes rankedBy :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and gratitude generation :: "'r"
    and mother father :: "'p"
  assumes "rankedBy gratitude mother father"
    "rankedBy generation father mother"
    "\<forall> r a b. rankedBy r a b \<longrightarrow> \<not> rankedBy r b a"
  shows "gratitude \<noteq> generation"
  using assms by blast

end
