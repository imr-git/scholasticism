theory Understanding_And_Judgment_Disputed
  imports Understanding_Disputed
begin

lemma intellectual_light_with_lagging_affection_challenges_identification_of_every_insight_with_sanctifying_grace:
  fixes understanding affectionInOrder sanctifyingGrace :: "'p \<Rightarrow> bool"
    and thinker :: "'p"
  assumes "understanding thinker"
    "\<not> affectionInOrder thinker"
    "\<forall> p. sanctifyingGrace p \<longrightarrow> affectionInOrder p"
  shows "\<exists> p. understanding p \<and> \<not> sanctifyingGrace p"
  using assms by blast

lemma identifying_prophetic_interpretation_with_the_gift_would_give_a_counterexample_from_prophecy_without_grace:
  fixes prophesies understandingGift sanctifyingGrace :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "prophesies prophet \<and> \<not> sanctifyingGrace prophet"
    "\<forall> p. prophesies p \<longrightarrow> understandingGift p"
  shows "\<not> (\<forall> p. understandingGift p \<longrightarrow> sanctifyingGrace p)"
  using assms by blast

lemma if_all_faith_entails_the_corresponding_gift_then_unformed_faith_supplies_the_objection:
  fixes faith understandingGift sanctifyingGrace :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "faith believer \<and> \<not> sanctifyingGrace believer"
    "\<forall> p. faith p \<longrightarrow> understandingGift p"
  shows "\<exists> p. understandingGift p \<and> \<not> sanctifyingGrace p"
  using assms by blast

lemma coming_to_christ_links_the_gift_to_grace_under_a_johannine_interpretation:
  fixes gift learnsFromFather comesToChrist inGrace :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. gift p \<longrightarrow> learnsFromFather p"
    "\<forall> p. learnsFromFather p \<longrightarrow> comesToChrist p"
    "\<forall> p. comesToChrist p \<longrightarrow> inGrace p"
  shows "\<forall> p. gift p \<longrightarrow> inGrace p"
  using assms by blast

lemma a_particular_illumination_can_fall_short_of_right_estimation_of_the_last_end:
  fixes illuminated judgesEndRightly completeGift :: "'p \<Rightarrow> bool"
    and thinker :: "'p"
  assumes "illuminated thinker"
    "\<not> judgesEndRightly thinker"
    "\<forall> p. completeGift p \<longrightarrow> judgesEndRightly p"
  shows "\<exists> p. illuminated p \<and> \<not> completeGift p"
  using assms by blast

lemma understanding_a_prophetic_disclosure_has_a_different_object_from_right_judgment_of_ones_end:
  fixes understandsMessage :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and rightlyEstimatesEnd :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
    and vision :: "'c"
  assumes "understandsMessage speaker vision"
    "\<not> rightlyEstimatesEnd speaker"
  shows "\<not> (\<forall> p c. understandsMessage p c \<longrightarrow> rightlyEstimatesEnd p)"
  using assms by blast

lemma assenting_to_a_proposed_teaching_need_not_include_right_perception_of_the_end:
  fixes assents inGrace perceivesEndRightly :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "assents believer"
    "\<not> inGrace believer"
    "\<forall> p. perceivesEndRightly p \<longrightarrow> inGrace p"
  shows "\<exists> p. assents p \<and> \<not> perceivesEndRightly p"
  using assms by blast

lemma identifying_the_opposed_defects_would_identify_gifts_only_under_a_rule_about_opposites:
  fixes contrary :: "'g \<Rightarrow> 'f"
    and understanding wisdom :: "'g"
  assumes "contrary understanding = contrary wisdom"
    "\<forall> g h. contrary g = contrary h \<longrightarrow> g = h"
  shows "understanding = wisdom"
  using assms by blast

lemma a_restriction_to_naturally_self_evident_principles_would_leave_no_distinct_subject_for_the_gift:
  fixes availableToNature assentedByFaith distinctByThatDivision :: "'c \<Rightarrow> bool"
    and content :: "'c"
  assumes "availableToNature content \<or> assentedByFaith content"
    "\<forall> c. availableToNature c \<longrightarrow> \<not> distinctByThatDivision c"
    "\<forall> c. assentedByFaith c \<longrightarrow> \<not> distinctByThatDivision c"
  shows "\<not> distinctByThatDivision content"
  using assms by blast

lemma coverage_of_both_domains_would_imply_total_coverage_only_if_domain_exhausted_the_differences:
  fixes speculative practical coveredByUnderstanding :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. speculative c \<or> practical c"
    "\<forall> c. speculative c \<longrightarrow> coveredByUnderstanding c"
    "\<forall> c. practical c \<longrightarrow> coveredByUnderstanding c"
  shows "\<forall> c. coveredByUnderstanding c"
  using assms by blast

lemma distinct_positions_in_a_faithful_enumeration_distinguish_the_gifts:
  fixes entry :: "'g \<Rightarrow> 'i"
    and understanding wisdom :: "'g"
  assumes "entry understanding \<noteq> entry wisdom"
  shows "understanding \<noteq> wisdom"
  using assms by auto

datatype intellectual_gift = Gift_Understanding | Gift_Wisdom | Gift_Knowledge | Gift_Counsel
datatype intellectual_defect = Dullness | Folly | Ignorance | Rashness
fun corrects_defect where
  "corrects_defect Gift_Understanding = Dullness"
| "corrects_defect Gift_Wisdom = Folly"
| "corrects_defect Gift_Knowledge = Ignorance"
| "corrects_defect Gift_Counsel = Rashness"

lemma the_four_intellectual_gifts_address_four_distinct_defects:
  "(\<forall>g h. corrects_defect g = corrects_defect h \<longrightarrow> g = h) \<and> (\<forall>d. \<exists>g. corrects_defect g = d)"
proof
  show "\<forall>g h. corrects_defect g = corrects_defect h \<longrightarrow> g = h"
    by (metis corrects_defect.simps intellectual_defect.distinct intellectual_gift.exhaust)
  show "\<forall>d. \<exists>g. corrects_defect g = d"
    by (metis corrects_defect.simps intellectual_defect.exhaust)
qed

lemma one_revealed_principle_can_be_assented_to_and_understood_in_respect_of_its_meaning:
  fixes assents graspsMeaning :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and believer :: "'p"
    and article :: "'c"
  assumes "assents believer article"
    "graspsMeaning believer article"
  shows "\<exists> c. assents believer c \<and> graspsMeaning believer c"
  using assms by blast

lemma apprehension_can_extend_to_both_domains_without_exhausting_acts_of_judgment:
  fixes apprehension makesJudgment speculative practical :: "'a \<Rightarrow> bool"
    and first second assessment :: "'a"
  assumes "apprehension first \<and> speculative first"
    "apprehension second \<and> practical second"
    "makesJudgment assessment \<and> \<not> apprehension assessment"
  shows "(\<exists> a. apprehension a \<and> speculative a) \<and> (\<exists> a. apprehension a \<and> practical a) \<and> \<not> (\<forall> a. makesJudgment a \<longrightarrow> apprehension a)"
  using assms by blast

lemma a_strictly_affective_reading_of_every_purity_would_exclude_the_intellectual_gift_from_the_beatitude:
  fixes facultyOf :: "'g \<Rightarrow> 'f"
    and corresponds :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and understanding purity :: "'g"
  assumes "facultyOf understanding \<noteq> facultyOf purity"
    "\<forall> g h. corresponds g h \<longrightarrow> facultyOf g = facultyOf h"
  shows "\<not> corresponds understanding purity"
  using assms by blast

lemma the_testimony_in_acts_supplies_a_reason_to_associate_purity_with_faith:
  fixes purifiedByFaith obtainsPurity :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "purifiedByFaith hearer"
    "\<forall> p. purifiedByFaith p \<longrightarrow> obtainsPurity p"
  shows "\<exists> p. purifiedByFaith p \<and> obtainsPurity p"
  using assms by blast

lemma requiring_complete_present_fulfillment_would_exclude_a_beatitude_promising_future_vision:
  fixes fulfilledNow correspondsToGift :: "'b \<Rightarrow> bool"
    and promisedVision :: "'b"
  assumes "\<not> fulfilledNow promisedVision"
    "\<forall> b. correspondsToGift b \<longrightarrow> fulfilledNow b"
  shows "\<not> correspondsToGift promisedVision"
  using assms by blast

lemma augustine_connects_a_purified_eye_with_receptivity_to_the_promised_vision:
  fixes purifiedEye disposedToVision :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "purifiedEye person"
    "\<forall> p. purifiedEye p \<longrightarrow> disposedToVision p"
  shows "\<exists> p. purifiedEye p \<and> disposedToVision p"
  using assms by blast

lemma a_present_beginning_can_be_related_to_the_future_fulfillment_it_does_not_yet_realize:
  fixes beginningOfVision fullVision :: "'t \<Rightarrow> bool"
    and now future :: "'t"
  assumes "beginningOfVision now \<and> \<not> fullVision now"
    "fullVision future"
  shows "(\<exists> t. beginningOfVision t \<and> \<not> fullVision t) \<and> (\<exists> t. fullVision t)"
  using assms by blast

lemma if_fruit_were_a_single_asymmetric_relation_the_prior_fruit_of_faith_could_not_reverse_it:
  fixes fruitOf :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and understanding faith :: "'g"
  assumes "fruitOf understanding faith"
    "\<forall> x y. fruitOf x y \<longrightarrow> \<not> fruitOf y x"
  shows "\<not> fruitOf faith understanding"
  using assms by blast

lemma the_foundational_priority_of_faith_would_exclude_its_being_a_later_fruit_in_the_same_respect:
  fixes precedes fruitOf :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and faith understanding :: "'g"
  assumes "precedes faith understanding"
    "\<forall> x y. fruitOf x y \<longrightarrow> \<not> precedes x y"
  shows "\<not> fruitOf faith understanding"
  using assms by blast

lemma a_single_intellectual_fruit_cannot_supply_an_exclusive_one_to_one_pairing_for_every_intellectual_gift:
  fixes assigned :: "'g \<Rightarrow> 'f"
    and understanding wisdom :: "'g"
    and faith :: "'f"
  assumes "assigned understanding = faith"
    "assigned wisdom = faith"
    "understanding \<noteq> wisdom"
  shows "\<not> (\<forall> x y. assigned x = assigned y \<longrightarrow> x = y)"
  using assms by metis

lemma the_fruit_named_faith_can_be_read_as_the_certainty_toward_which_understanding_is_ordered:
  fixes orderedTo bearsFruit :: "'g \<Rightarrow> 'e \<Rightarrow> bool"
    and understanding :: "'g"
    and certainty :: "'e"
  assumes "orderedTo understanding certainty"
    "\<forall> g e. orderedTo g e \<longrightarrow> bearsFruit g e"
  shows "bearsFruit understanding certainty"
  using assms by blast

lemma faith_as_a_virtue_and_the_certainty_named_its_fruit_can_occupy_different_positions:
  fixes preparesFor :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and virtue understanding certainty :: "'s"
  assumes "preparesFor virtue understanding"
    "preparesFor understanding certainty"
    "virtue \<noteq> certainty"
  shows "\<exists> x y z. x \<noteq> z \<and> preparesFor x y \<and> preparesFor y z"
  using assms by blast

lemma grasping_the_proposal_precedes_assent_while_a_deeper_grasp_can_follow_it:
  fixes precedes :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and firstGrasp assent fullGrasp certainty :: "'s"
  assumes "precedes firstGrasp assent"
    "precedes assent fullGrasp"
    "precedes fullGrasp certainty"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes firstGrasp fullGrasp \<and> precedes assent certainty"
  using assms by blast

lemma several_speculative_gifts_can_share_certainty_as_their_fruit:
  fixes mayYield :: "'g \<Rightarrow> 'f \<Rightarrow> bool"
    and wisdom understanding knowledge :: "'g"
    and certainty :: "'f"
  assumes "mayYield wisdom certainty \<and> mayYield understanding certainty \<and> mayYield knowledge certainty"
    "wisdom \<noteq> understanding"
  shows "\<exists> f. mayYield wisdom f \<and> mayYield understanding f \<and> mayYield knowledge f \<and> wisdom \<noteq> understanding"
  using assms by blast

end
