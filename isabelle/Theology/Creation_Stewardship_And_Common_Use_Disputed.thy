theory Creation_Stewardship_And_Common_Use_Disputed
  imports Liberty_Of_Movement_And_The_Reach_Of_An_Injury_Disputed Justice_And_Possession
begin

lemma the_psalm_about_the_lords_earth_excludes_human_claims_to_the_same_independent_dominion:
  fixes godsByCreation claimedIndependently justifiedClaim :: "'g \<Rightarrow> bool"
    and earth :: "'g"
  assumes "godsByCreation earth"
    "claimedIndependently earth"
    "\<forall> g. godsByCreation g \<longrightarrow> claimedIndependently g \<longrightarrow> \<not> justifiedClaim g"
  shows "\<not> justifiedClaim earth"
  using assms by blast

lemma the_rich_mans_claim_to_unreceived_goods_is_defeated_by_their_received_origin:
  fixes originallyBrought received :: "'g \<Rightarrow> bool"
    and harvest :: "'g"
  assumes "received harvest"
    "\<forall> x. received x \<longrightarrow> \<not> originallyBrought x"
  shows "\<not> originallyBrought harvest"
  using assms by blast

lemma the_ambrosian_objection_needs_a_premise_identifying_dominion_with_power_over_nature:
  fixes dominion givesNature :: "'g \<Rightarrow> bool"
    and creature :: "'g"
  assumes "\<forall> g. dominion g \<longrightarrow> givesNature g"
    "\<not> givesNature creature"
  shows "\<not> dominion creature"
  using assms by blast

lemma the_psalmists_subjection_of_creatures_to_humanity_entails_some_human_use_on_the_given_reading:
  fixes subjectForUse available :: "'g \<Rightarrow> bool"
    and creature :: "'g"
  assumes "subjectForUse creature"
    "\<forall> g. subjectForUse g \<longrightarrow> available g"
  shows "\<exists> g. available g"
  using assms by blast

lemma divine_creation_and_the_providential_order_to_human_sustenance_can_belong_to_one_good:
  fixes underDivineDominion forSustenance humanUse :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "underDivineDominion food"
    "forSustenance food"
    "\<forall> g. forSustenance g \<longrightarrow> humanUse g"
  shows "\<exists> g. underDivineDominion g \<and> humanUse g"
  using assms by blast

lemma acknowledging_a_gift_and_claiming_to_be_its_first_source_are_incompatible:
  fixes receivedFromGod claimedUnderived :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "receivedFromGod goods"
    "claimedUnderived goods"
  shows "\<not> (\<forall> g. claimedUnderived g \<longrightarrow> \<not> receivedFromGod g)"
  using assms by blast

lemma the_objection_about_natures_leaves_the_distinct_power_of_use_open:
  fixes humanUse humanGivesNature :: "'g \<Rightarrow> bool"
    and creature :: "'g"
  assumes "humanUse creature"
    "\<not> humanGivesNature creature"
  shows "\<not> (\<forall> g. humanUse g \<longrightarrow> humanGivesNature g)"
  using assms by (rule power_to_use_a_created_thing_does_not_imply_power_over_its_nature)

lemma the_first_objection_depends_on_reading_natural_community_as_a_positive_ban_on_division:
  fixes naturallyRequiresUndivided divides lawfulDivision :: "'g \<Rightarrow> bool"
    and thing :: "'g"
  assumes "naturallyRequiresUndivided thing"
    "divides thing"
    "\<forall> g. naturallyRequiresUndivided g \<longrightarrow> divides g \<longrightarrow> \<not> lawfulDivision g"
  shows "\<not> lawfulDivision thing"
  using assms by blast

lemma basils_theatre_analogy_turns_on_excluding_later_participants_from_a_common_use:
  fixes commonUse :: "'g \<Rightarrow> bool"
    and bars defeatsUse :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and firstArrival :: "'p"
    and theatre :: "'g"
  assumes "commonUse theatre"
    "bars firstArrival theatre"
    "\<forall> p g. commonUse g \<longrightarrow> bars p g \<longrightarrow> defeatsUse p g"
  shows "defeatsUse firstArrival theatre"
  using assms by blast

lemma ambroses_prohibition_applies_to_a_claim_of_exclusive_use_of_what_is_common:
  fixes common exclusiveClaim legitimateClaim :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "common good"
    "exclusiveClaim good"
    "\<forall> g. common g \<longrightarrow> exclusiveClaim g \<longrightarrow> \<not> legitimateClaim g"
  shows "\<not> legitimateClaim good"
  using assms by blast

lemma augustines_example_of_a_property_holding_church_member_refutes_a_universal_exclusion:
  fixes holdsGoods admitted :: "'p \<Rightarrow> bool"
    and memberOfChurch :: "'p"
  assumes "holdsGoods memberOfChurch"
    "admitted memberOfChurch"
  shows "\<not> (\<forall> p. holdsGoods p \<longrightarrow> \<not> admitted p)"
  using assms by blast

lemma absence_of_a_natural_allocation_does_not_forbid_a_consistent_positive_allocation:
  fixes natural positive :: "'s \<Rightarrow> bool"
    and allotted commonHolding :: "'s"
  assumes "\<forall> s. positive s \<longrightarrow> natural s"
    "positive allotted"
    "natural commonHolding"
    "\<not> positive commonHolding"
  shows "natural allotted \<and> \<not> (\<forall> s. natural s \<longrightarrow> positive s)"
  using assms by blast

lemma a_single_steward_can_open_access_for_every_participant:
  "\<exists>(administers :: bool \<Rightarrow> bool) hasAccess.
     (\<exists>p. administers p \<and> (\<forall>q. administers q \<longrightarrow> q = p)) \<and>
     (\<forall>p. hasAccess p) \<and> (\<exists>p. hasAccess p \<and> \<not> administers p)"
  apply (rule exI[of _ "\<lambda>p. p = True"])
  apply (rule exI[of _ "\<lambda>_. True"])
  by auto

lemma ambroses_warning_about_surplus_concerns_the_goods_available_for_others_use:
  fixes surplus commonInUse exclusivelyForOwner :: "'g \<Rightarrow> bool"
    and reserve :: "'g"
  assumes "surplus reserve"
    "\<forall> g. surplus g \<longrightarrow> commonInUse g"
    "\<forall> g. commonInUse g \<longrightarrow> \<not> exclusivelyForOwner g"
  shows "\<not> exclusivelyForOwner reserve"
  using assms by blast

end
