theory Understanding_Disputed
  imports Effects_Of_Faith_Disputed Faith_Understanding
begin

lemma identifying_every_understanding_with_a_natural_habit_excludes_an_added_gift:
  fixes naturalPrinciples addedGift :: "'h \<Rightarrow> bool"
    and understanding :: "'h"
  assumes "naturalPrinciples understanding"
    "\<forall> h. naturalPrinciples h \<longrightarrow> \<not> addedGift h"
  shows "\<not> addedGift understanding"
  using assms by blast

lemma restricting_the_name_of_a_gift_to_the_manner_of_the_recipient_favors_discursive_reason:
  fixes knowsDiscursively giftNamedAfterReason :: "'p \<Rightarrow> bool"
    and human :: "'p"
  assumes "knowsDiscursively human"
    "\<forall> p. knowsDiscursively p \<longrightarrow> giftNamedAfterReason p"
  shows "giftNamedAfterReason human"
  using assms by blast

lemma a_parity_rule_for_the_names_of_faculties_would_exclude_understanding_as_a_name_of_a_gift:
  fixes namesGift :: "'f \<Rightarrow> bool"
    and intellect will :: "'f"
  assumes "\<not> namesGift will"
    "namesGift intellect \<longrightarrow> namesGift will"
  shows "\<not> namesGift intellect"
  using assms by blast

lemma isaiahs_enumeration_places_understanding_among_the_spirits_gifts:
  fixes namedByIsaiah belongsToSpirit :: "'g \<Rightarrow> bool"
    and understanding :: "'g"
  assumes "namedByIsaiah understanding"
    "\<forall> g. namedByIsaiah g \<longrightarrow> belongsToSpirit g"
  shows "\<exists> g. namedByIsaiah g \<and> belongsToSpirit g"
  using assms by blast

lemma natural_principles_can_be_known_while_a_further_end_calls_for_higher_light:
  fixes knownNaturally neededForEnd :: "'c \<Rightarrow> bool"
    and principle further :: "'c"
  assumes "knownNaturally principle"
    "\<not> knownNaturally further"
    "neededForEnd further"
  shows "(\<exists> c. knownNaturally c) \<and> \<not> (\<forall> c. neededForEnd c \<longrightarrow> knownNaturally c)"
  using assms by blast

lemma discursive_reasoning_can_begin_and_end_in_acts_of_understanding:
  fixes initialGrasp resultingGrasp :: "'c \<Rightarrow> bool"
    and reasonFrom :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and premise result :: "'c"
  assumes "initialGrasp premise"
    "reasonFrom premise result"
    "\<forall> c d. initialGrasp c \<longrightarrow> reasonFrom c d \<longrightarrow> resultingGrasp d"
  shows "\<exists> c. initialGrasp c \<and> reasonFrom c result \<and> resultingGrasp result"
  using assms by blast

lemma two_faculty_names_can_differ_in_whether_they_also_signify_an_excellence:
  fixes facultyName signifiesExcellence :: "'f \<Rightarrow> bool"
    and understanding will :: "'f"
  assumes "facultyName understanding \<and> facultyName will"
    "signifiesExcellence understanding"
    "\<not> signifiesExcellence will"
  shows "(\<exists> f. facultyName f \<and> signifiesExcellence f) \<and> \<not> (\<forall> f. facultyName f \<longrightarrow> signifiesExcellence f)"
  using assms by blast

lemma if_understanding_were_always_comprehensive_it_would_exclude_faith_in_that_respect:
  fixes understood comprehended believedAsUnseen :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. understood c \<longrightarrow> comprehended c"
    "\<forall> c. believedAsUnseen c \<longrightarrow> \<not> comprehended c"
  shows "\<forall> c. believedAsUnseen c \<longrightarrow> \<not> understood c"
  using assms by blast

lemma identifying_intellectual_understanding_with_full_vision_precludes_faith_in_the_same_object:
  fixes understood seen believed :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. understood c \<longrightarrow> seen c"
    "\<forall> c. believed c \<longrightarrow> \<not> seen c"
  shows "\<forall> c. understood c \<longrightarrow> \<not> believed c"
  using assms by blast

lemma an_argument_from_the_exclusion_of_science_needs_an_order_of_incompatible_states:
  fixes understands holdsByFaith demonstrativelyKnown :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. understands c \<longrightarrow> demonstrativelyKnown c"
    "\<forall> c. demonstrativelyKnown c \<longrightarrow> \<not> holdsByFaith c"
  shows "\<forall> c. understands c \<longrightarrow> \<not> holdsByFaith c"
  using assms by blast

lemma the_disciples_can_receive_scriptural_understanding_as_believers:
  fixes believer understandsScripture :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "believer disciple"
    "understandsScripture disciple"
  shows "\<not> (\<forall> p. believer p \<longrightarrow> \<not> understandsScripture p)"
  using assms by blast

lemma partial_intelligence_of_the_teaching_and_absence_of_comprehensive_vision_can_coexist:
  fixes partiallyUnderstood comprehended believed :: "'c \<Rightarrow> bool"
    and claim :: "'c"
  assumes "partiallyUnderstood claim"
    "\<not> comprehended claim"
    "believed claim"
  shows "\<exists> c. partiallyUnderstood c \<and> believed c \<and> \<not> comprehended c"
  using assms by blast

lemma excluding_every_singular_action_from_the_lofty_would_restrict_the_gift_to_speculation:
  fixes receivedByGift lofty particularAct :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. receivedByGift x \<longrightarrow> lofty x"
    "\<forall> x. particularAct x \<longrightarrow> \<not> lofty x"
  shows "\<forall> x. particularAct x \<longrightarrow> \<not> receivedByGift x"
  using assms by blast

lemma limiting_the_gift_exclusively_to_necessary_objects_would_exclude_contingent_practical_matters:
  fixes objectOfGift necessary practicalContingent :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. objectOfGift x \<longrightarrow> necessary x"
    "\<forall> x. practicalContingent x \<longrightarrow> \<not> necessary x"
  shows "\<forall> x. practicalContingent x \<longrightarrow> \<not> objectOfGift x"
  using assms by blast

lemma an_exhaustively_natural_account_of_human_actions_would_exclude_a_higher_rule_for_them:
  fixes ordinaryAction exceedsNaturalReason subjectOfGift :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. ordinaryAction x \<longrightarrow> \<not> exceedsNaturalReason x"
    "\<forall> x. subjectOfGift x \<longrightarrow> exceedsNaturalReason x"
  shows "\<forall> x. ordinaryAction x \<longrightarrow> \<not> subjectOfGift x"
  using assms by blast

lemma the_psalm_attributes_good_understanding_to_those_who_act:
  fixes acts goodUnderstanding :: "'p \<Rightarrow> bool"
    and doer :: "'p"
  assumes "acts doer"
    "\<forall> p. acts p \<longrightarrow> goodUnderstanding p"
  shows "\<exists> p. acts p \<and> goodUnderstanding p"
  using assms by blast

lemma a_singular_action_can_be_considered_in_relation_to_eternal_law_and_beatitude:
  fixes singular referredToEternalLaw nobleByRelation :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "singular deed"
    "referredToEternalLaw deed"
    "\<forall> a. referredToEternalLaw a \<longrightarrow> nobleByRelation a"
  shows "\<exists> a. singular a \<and> nobleByRelation a"
  using assms by blast

lemma a_necessary_principle_can_be_considered_as_the_rule_of_a_contingent_act:
  fixes necessary :: "'r \<Rightarrow> bool"
    and contingent :: "'a \<Rightarrow> bool"
    and regulates :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and ruleOfAction :: "'r"
    and deed :: "'a"
  assumes "necessary ruleOfAction"
    "contingent deed"
    "regulates ruleOfAction deed"
  shows "\<exists> r a. necessary r \<and> contingent a \<and> regulates r a"
  using assms by blast

lemma one_deed_can_be_measured_by_natural_reason_and_by_a_rule_exceeding_it:
  fixes receivedNaturally :: "'r \<Rightarrow> bool"
    and regulates :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and naturalRule eternalLaw :: "'r"
    and deed :: "'a"
  assumes "receivedNaturally naturalRule \<and> regulates naturalRule deed"
    "\<not> receivedNaturally eternalLaw \<and> regulates eternalLaw deed"
  shows "(\<exists> r. receivedNaturally r \<and> regulates r deed) \<and> (\<exists> r. \<not> receivedNaturally r \<and> regulates r deed)"
  using assms by blast

lemma treating_the_gift_as_excluding_every_instance_of_dullness_yields_an_objection_from_graced_believers:
  fixes inGrace dull hasGift :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "inGrace person"
    "dull person"
    "\<forall> p. hasGift p \<longrightarrow> \<not> dull p"
  shows "\<not> (\<forall> p. inGrace p \<longrightarrow> hasGift p)"
  using assms by blast

lemma prayer_for_understanding_can_be_read_as_a_witness_against_every_believer_already_having_it:
  fixes believes praysForUnderstanding lacksGift :: "'p \<Rightarrow> bool"
    and supplicant :: "'p"
  assumes "believes supplicant"
    "praysForUnderstanding supplicant"
    "\<forall> p. praysForUnderstanding p \<longrightarrow> lacksGift p"
  shows "\<exists> p. believes p \<and> lacksGift p"
  using assms by blast

lemma an_apparent_withdrawal_from_a_graced_person_challenges_an_unqualified_persistence_claim:
  fixes graceHeld penetrationMissing giftPresent :: "'t \<Rightarrow> bool"
    and episode :: "'t"
  assumes "graceHeld episode"
    "penetrationMissing episode"
    "\<forall> t. penetrationMissing t \<longrightarrow> \<not> giftPresent t"
  shows "\<not> (\<forall> t. graceHeld t \<longrightarrow> giftPresent t)"
  using assms by blast

lemma the_psalm_and_johns_darkness_imagery_support_a_condition_on_those_in_grace:
  fixes inGrace lacksUnderstanding walksInDarkness :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lacksUnderstanding p \<longrightarrow> walksInDarkness p"
    "\<forall> p. inGrace p \<longrightarrow> \<not> walksInDarkness p"
  shows "\<forall> p. inGrace p \<longrightarrow> \<not> lacksUnderstanding p"
  using assms by blast

lemma adequate_understanding_of_what_is_necessary_can_coexist_with_dullness_elsewhere:
  fixes necessary understood :: "'c \<Rightarrow> bool"
    and ancillary :: "'c"
  assumes "\<forall> c. necessary c \<longrightarrow> understood c"
    "\<not> understood ancillary"
  shows "(\<forall> c. necessary c \<longrightarrow> understood c) \<and> \<not> necessary ancillary"
  using assms by blast

lemma knowing_that_an_article_is_to_be_believed_is_weaker_than_comprehending_it_fully:
  fixes recognizesAsCredible comprehends :: "'c \<Rightarrow> bool"
    and article :: "'c"
  assumes "recognizesAsCredible article"
    "\<not> comprehends article"
  shows "\<not> (\<forall> c. recognizesAsCredible c \<longrightarrow> comprehends c)"
  using assms by blast

lemma the_loss_of_clarity_about_a_secondary_matter_does_not_remove_all_necessary_instruction:
  fixes required clear :: "'c \<Rightarrow> bool"
    and secondary :: "'c"
  assumes "\<forall> c. required c \<longrightarrow> clear c"
    "\<not> clear secondary"
  shows "\<not> required secondary \<and> \<not> (\<forall> c. clear c)"
  using assms by blast

end
