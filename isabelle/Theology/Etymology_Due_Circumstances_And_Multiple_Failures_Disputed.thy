theory Etymology_Due_Circumstances_And_Multiple_Failures_Disputed
  imports The_Beneficiaries_Of_Praise_And_The_End_Of_Song_Disputed Superstition_And_Measure Moral_Goodness
begin

lemma the_gloss_on_colossians_excludes_opposition_only_if_its_use_of_religion_is_univocal:
  fixes calledReligion virtuousReligion opposedToReligion :: "'a \<Rightarrow> bool"
    and improperPractice :: "'a"
  assumes "calledReligion improperPractice"
    "\<forall> a. calledReligion a \<longrightarrow> virtuousReligion a"
    "\<forall> a. virtuousReligion a \<longrightarrow> \<not> opposedToReligion a"
  shows "\<not> opposedToReligion improperPractice"
  using assms by blast

lemma praying_for_the_survival_of_ones_children_does_not_by_itself_settle_the_moral_kind_of_the_prayer:
  fixes seeksSurvivalOfChildren fitting superstitious :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "seeksSurvivalOfChildren prayer"
    "fitting prayer"
    "\<forall> a. fitting a \<longrightarrow> \<not> superstitious a"
  shows "\<not> (\<forall> a. seeksSurvivalOfChildren a \<longrightarrow> superstitious a)"
  using assms by blast

lemma the_objection_treats_every_excess_of_worship_as_an_excess_in_the_amount_of_the_divine_return:
  fixes excessiveAmount proportionalExcess :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> excessiveAmount a"
    "\<forall> a. proportionalExcess a \<longrightarrow> excessiveAmount a"
  shows "\<not> (\<exists> a. proportionalExcess a)"
  using assms by blast

lemma augustines_first_string_relates_worship_of_the_one_god_to_the_exclusion_of_superstition:
  fixes observesFirstCommandment befittingReligion superstitious :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. befittingReligion a \<longrightarrow> observesFirstCommandment a"
    "\<forall> a. observesFirstCommandment a \<longrightarrow> \<not> superstitious a"
  shows "\<not> (\<exists> a. befittingReligion a \<and> superstitious a)"
  using assms by blast

lemma the_good_thief_illustrates_predication_by_skill_without_moral_approval:
  fixes goodAtPractice morallyGoodInPractice :: "'p \<Rightarrow> bool"
    and thief :: "'p"
  assumes "goodAtPractice thief"
    "\<not> morallyGoodInPractice thief"
  shows "\<not> (\<forall> p. goodAtPractice p \<longrightarrow> morallyGoodInPractice p)"
  using assms by blast

lemma iron_is_a_counterexample_to_reading_the_proposed_origin_of_lapis_as_its_definition:
  fixes canHurtFoot isStone :: "'g \<Rightarrow> bool"
    and iron :: "'g"
  assumes "canHurtFoot iron"
    "\<not> isStone iron"
  shows "\<not> (\<forall> g. canHurtFoot g \<longleftrightarrow> isStone g)"
  using assms by blast

lemma a_due_liturgical_circumstance_can_be_missing_even_where_the_object_of_worship_is_fitting:
  fixes fitsObject entirelyGood :: "'a \<Rightarrow> bool"
    and required observed :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and worship :: "'a"
    and dueManner :: "'c"
  assumes "fitsObject worship"
    "required worship dueManner"
    "\<not> observed worship dueManner"
    "\<forall> a c. entirelyGood a \<longrightarrow> required a c \<longrightarrow> observed a c"
  shows "fitsObject worship \<and> \<not> entirelyGood worship"
  using assms by (rule circumstance_can_spoil_an_objectively_fitting_act)

lemma a_single_positive_virtue_need_not_have_only_one_opposing_defect:
  fixes opposedTo :: "'d \<Rightarrow> 'v \<Rightarrow> bool"
    and religion :: "'v"
    and improperManner wrongRecipient :: "'d"
  assumes "opposedTo improperManner religion"
    "opposedTo wrongRecipient religion"
    "improperManner \<noteq> wrongRecipient"
  shows "\<not> (\<forall> d e. opposedTo d religion \<longrightarrow> opposedTo e religion \<longrightarrow> d = e)"
  using assms by blast

lemma the_objection_from_a_common_subject_excludes_other_objects_only_if_all_opposition_preserves_the_immediate_addressee:
  fixes opposedToReligion directedToGodImmediately :: "'a \<Rightarrow> bool"
    and misplacedAppeal :: "'a"
  assumes "\<not> directedToGodImmediately misplacedAppeal"
    "\<forall> a. opposedToReligion a \<longrightarrow> directedToGodImmediately a"
  shows "\<not> opposedToReligion misplacedAppeal"
  using assms by blast

lemma a_glosss_label_for_feigned_religion_does_not_alone_supply_an_additional_species:
  fixes feignedName improperManner :: "'k"
    and recognizedKind :: "'k \<Rightarrow> bool"
  assumes "recognizedKind feignedName"
    "feignedName = improperManner"
  shows "recognizedKind improperManner \<and> \<not> (feignedName \<noteq> improperManner)"
  using assms by auto

lemma augustines_classification_contains_distinct_cases_under_the_general_heading:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and devotion consultation :: "'a"
    and honor instruction :: "'g"
  assumes "endOf devotion = honor"
    "endOf consultation = instruction"
    "honor \<noteq> instruction"
  shows "devotion \<noteq> consultation"
  using assms by metis

definition integral_worship :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "integral_worship recipientFits mannerFits = (recipientFits \<and> mannerFits)"

lemma one_integral_good_can_fail_independently_in_its_recipient_or_in_its_manner:
  "integral_worship True True \<and> \<not> integral_worship False True \<and>
    \<not> integral_worship True False \<and> (False, True) \<noteq> (True, False)"
  by (simp add: integral_worship_def)

lemma the_classification_attaches_to_the_source_assumed_for_a_practice_and_not_to_the_human_event_considered_alone:
  fixes concernsHumanEvent reliesOnCondemnedSource fallsUnderThisBranch :: "'a \<Rightarrow> bool"
    and ordinaryInquiry :: "'a"
  assumes "concernsHumanEvent ordinaryInquiry"
    "\<not> reliesOnCondemnedSource ordinaryInquiry"
    "\<forall> a. fallsUnderThisBranch a \<longrightarrow> reliesOnCondemnedSource a"
  shows "\<exists> a. concernsHumanEvent a \<and> \<not> fallsUnderThisBranch a"
  using assms by blast

lemma a_practice_called_feigned_religion_can_fall_within_the_preexisting_class_of_an_improper_manner:
  fixes feignedInGloss directedToGod improperManner :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "feignedInGloss practice"
    "\<forall> a. feignedInGloss a \<longrightarrow> directedToGod a \<and> improperManner a"
  shows "\<exists> a. feignedInGloss a \<and> directedToGod a \<and> improperManner a"
  using assms by blast

end
