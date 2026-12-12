theory The_Root_Of_Infused_Virtues_And_The_Subject_Of_Grace
  imports Lombard_Grace_Virtue_And_Exercise_Arguments Divine_Favor_The_Gift_And_Its_Subject
begin

lemma identifying_operating_grace_with_faith_working_by_love_would_class_it_as_virtue:
  fixes grace livingFaith :: "'h"
    and virtue :: "'h \<Rightarrow> bool"
  assumes "grace = livingFaith"
    "virtue livingFaith"
  shows "virtue grace"
  using assms by metis

lemma the_first_act_in_which_grace_becomes_manifest_can_reveal_its_source_without_being_that_source:
  fixes lovingFaith grace :: "'h"
    and manifests derivesFrom :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "manifests lovingFaith grace"
    "derivesFrom lovingFaith grace"
    "\<forall> x. \<not> derivesFrom x x"
  shows "manifests lovingFaith grace \<and> lovingFaith \<noteq> grace"
  using assms by metis

lemma a_complete_definition_of_virtue_would_class_grace_as_a_virtue_if_its_goodness_were_predicated_in_just_that_sense:
  fixes grace :: "'h"
    and perfectsBearer perfectsWork virtue :: "'h \<Rightarrow> bool"
  assumes "perfectsBearer grace \<and> perfectsWork grace"
    "\<forall> h. perfectsBearer h \<longrightarrow> perfectsWork h \<longrightarrow> virtue h"
  shows "virtue grace"
  using assms by blast

lemma the_root_from_which_a_new_goodness_arises_and_the_disposition_measured_by_a_preexisting_nature_have_different_explanatory_roles:
  fixes grace virtue :: "'h"
    and givesStandard isMeasuredBy :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and selfGrounds :: "'h \<Rightarrow> bool"
  assumes "givesStandard grace virtue"
    "isMeasuredBy virtue grace"
    "\<forall> h. givesStandard h h \<longrightarrow> selfGrounds h"
    "\<not> selfGrounds grace"
  shows "(givesStandard grace virtue \<and> isMeasuredBy virtue grace) \<and> grace \<noteq> virtue"
  using assms by metis

lemma eliminating_shape_passible_quality_and_natural_power_leaves_disposition_but_identifying_every_mental_disposition_as_virtue_is_an_extra_step:
  fixes grace :: "'h"
    and shape affect power disposition virtue :: "'h \<Rightarrow> bool"
  assumes "shape grace \<or> affect grace \<or> power grace \<or> disposition grace"
    "\<not> shape grace \<and> \<not> affect grace \<and> \<not> power grace"
    "\<forall> h. disposition h \<longrightarrow> virtue h"
  shows "disposition grace \<and> virtue grace"
  using assms by blast

lemma a_root_and_its_derived_operative_habit_can_share_the_first_kind_of_quality_without_being_identical:
  fixes grace virtue :: "'h"
    and disposition :: "'h \<Rightarrow> bool"
    and fromRoot :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "disposition grace \<and> disposition virtue"
    "fromRoot virtue grace"
    "\<forall> h. \<not> fromRoot h h"
  shows "(disposition grace \<and> disposition virtue) \<and> grace \<noteq> virtue"
proof -
  note difference = the_light_of_grace_differs_from_the_virtues_derived_from_it[where derivesFrom=fromRoot and grace=grace and virtue=virtue, OF assms(2,3)]
  from assms(1) difference show ?thesis by (rule conjI)
qed

lemma faith_and_hope_can_survive_without_sanctifying_grace_while_charity_is_distinguished_by_priority_of_origin:
  fixes grace faith hope charity :: "'h"
    and disciple :: "'p"
    and has :: "'p \<Rightarrow> 'h \<Rightarrow> bool"
    and before :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "has disciple faith \<and> has disciple hope \<and> \<not> has disciple grace"
    "before grace charity"
    "\<forall> h. \<not> before h h"
  shows "(grace \<noteq> faith \<and> grace \<noteq> hope) \<and> grace \<noteq> charity"
  using assms by metis

lemma the_two_names_of_one_gift_on_the_reported_account_do_not_identify_the_root_of_supernatural_life_with_a_virtue_derived_from_it:
  fixes gift operative :: "'h"
    and early later :: "'s"
    and prepares assists :: "'h \<Rightarrow> 's \<Rightarrow> bool"
    and acts :: "'s \<Rightarrow> bool"
    and grace virtue operating cooperating :: "'h \<Rightarrow> bool"
    and derives :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "grace gift \<and> virtue gift \<and> prepares gift early \<and> assists gift later"
    "\<not> acts early"
    "acts later"
    "\<forall> g. prepares g early \<longrightarrow> operating g"
    "\<forall> g. assists g later \<longrightarrow> cooperating g"
    "derives operative gift"
    "\<forall> h. \<not> derives h h"
  shows "((operating gift \<and> cooperating gift) \<and> early \<noteq> later) \<and> gift \<noteq> operative"
proof -
  note master = on_the_reported_one_gift_account_the_operating_and_cooperating_names_follow_distinct_effects_of_the_same_virtue[where gift=gift and early=early and later=later and prepares=prepares and assists=assists and acts=acts and grace=grace and virtue=virtue and operating=operating and cooperating=cooperating, OF assms(1-5)]
  note distinct = the_light_of_grace_differs_from_the_virtues_derived_from_it[where derivesFrom=derives and grace=gift and virtue=operative, OF assms(6,7)]
  from master distinct show ?thesis by blast
qed

lemma the_rider_comparison_locates_grace_in_the_will_only_if_everything_that_moves_a_power_inheres_in_that_power:
  fixes grace :: "'h"
    and will :: "'s"
    and moves inheresIn :: "'h \<Rightarrow> 's \<Rightarrow> bool"
  assumes "moves grace will"
    "\<forall> h s. moves h s \<longrightarrow> inheresIn h s"
  shows "inheresIn grace will"
  using assms by blast

lemma grace_can_move_a_power_through_an_infused_virtue_while_its_proper_subject_is_prior_to_that_power:
  fixes grace virtue :: "'h"
    and will essence :: "'s"
    and subjectOf :: "'h \<Rightarrow> 's"
    and fromRoot :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and moves :: "'h \<Rightarrow> 's \<Rightarrow> bool"
  assumes "subjectOf grace = essence \<and> essence \<noteq> will"
    "fromRoot virtue grace \<and> moves virtue will"
    "\<forall> h r s. fromRoot h r \<longrightarrow> moves h s \<longrightarrow> moves r s"
  shows "moves grace will \<and> subjectOf grace \<noteq> will"
  using assms by metis

lemma an_immediate_power_from_which_an_act_proceeds_need_not_exhaust_what_principally_accounts_for_its_merit:
  fixes grace :: "'h"
    and powerOfAct :: "'s"
    and beginsMerit :: "'h \<Rightarrow> bool"
    and principleIn :: "'h \<Rightarrow> 's \<Rightarrow> bool"
  assumes "beginsMerit grace"
    "\<forall> h. beginsMerit h \<longrightarrow> principleIn h powerOfAct"
  shows "principleIn grace powerOfAct"
  using assms by blast

lemma grace_reaches_a_meritorious_act_through_virtue_just_as_an_essence_reaches_a_vital_act_through_a_power:
  fixes grace virtue act :: "'n"
    and explains :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "explains grace virtue"
    "explains virtue act"
    "\<forall> a b c. explains a b \<longrightarrow> explains b c \<longrightarrow> explains a c"
    "\<forall> x. \<not> explains x x"
  shows "explains grace act \<and> grace \<noteq> virtue"
  using assms by metis

lemma an_objection_from_plant_and_animal_souls_follows_only_on_a_univocal_sufficient_criterion_of_capacity:
  fixes plant :: "'s"
    and hasEssence capable :: "'s \<Rightarrow> bool"
  assumes "hasEssence plant"
    "\<not> capable plant"
  shows "\<not> (\<forall> s. hasEssence s \<longrightarrow> capable s)"
  using assms by blast

lemma capacity_founded_on_the_essence_of_a_rational_soul_does_not_extend_to_everything_that_has_some_soul:
  fixes human plant :: "'s"
    and soul rational capacity :: "'s \<Rightarrow> bool"
  assumes "soul human \<and> rational human"
    "soul plant \<and> \<not> rational plant"
    "\<forall> s. capacity s \<longleftrightarrow> rational s"
  shows "(capacity human \<and> \<not> capacity plant) \<and> \<not> (\<forall> s. soul s \<longrightarrow> capacity s)"
  using assms by blast

lemma priority_in_understanding_becomes_an_objection_only_if_it_allows_abstraction_from_every_power_at_once:
  fixes soul :: "'s"
    and essencePrior conceiveWithoutPowers absurd :: "'s \<Rightarrow> bool"
  assumes "essencePrior soul"
    "\<forall> s. essencePrior s \<longrightarrow> conceiveWithoutPowers s"
    "\<forall> s. conceiveWithoutPowers s \<longrightarrow> absurd s"
  shows "absurd soul"
  using assms by blast

lemma a_rational_species_can_be_identified_by_its_natural_source_of_powers_even_in_a_counterfactual_supposition_of_their_absence:
  fixes soul :: "'s"
    and ofRationalSpecies naturallyGivesPowers hasActualPowers :: "'s \<Rightarrow> bool"
  assumes "naturallyGivesPowers soul"
    "\<forall> s. naturallyGivesPowers s \<longrightarrow> ofRationalSpecies s"
  shows "ofRationalSpecies soul \<and> (\<not> hasActualPowers soul \<longrightarrow> ofRationalSpecies soul)"
  using assms by blast

lemma regeneration_reaches_the_essence_first_if_generation_gives_being_before_it_gives_the_powers_of_operation:
  fixes regeneration :: "'g"
    and givesNewBeing foundsPowers :: "'g \<Rightarrow> bool"
    and priorToOperations :: "'g \<Rightarrow> bool"
  assumes "givesNewBeing regeneration"
    "\<forall> g. givesNewBeing g \<longrightarrow> foundsPowers g"
    "\<forall> g. givesNewBeing g \<longrightarrow> foundsPowers g \<longrightarrow> priorToOperations g"
  shows "foundsPowers regeneration \<and> priorToOperations regeneration"
  using assms by blast

lemma the_distinction_from_operative_virtue_excludes_a_power_as_the_proper_subject_of_the_root_and_leaves_the_essence:
  fixes grace :: "'h"
    and essence powerOfAct :: "'s"
    and subjectOf :: "'h \<Rightarrow> 's"
    and isOperativeVirtue :: "'h \<Rightarrow> bool"
    and derives :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "\<forall> v. isOperativeVirtue v \<longrightarrow> derives v grace"
    "\<forall> h. \<not> derives h h"
    "subjectOf grace = essence \<or> subjectOf grace = powerOfAct"
    "subjectOf grace = powerOfAct \<longrightarrow> isOperativeVirtue grace"
  shows "subjectOf grace = essence \<and> (\<forall> v. isOperativeVirtue v \<longrightarrow> grace \<noteq> v)"
proof -
  have distinct: "\<forall>v. isOperativeVirtue v \<longrightarrow> grace \<noteq> v"
  proof (intro allI impI)
    fix v assume "isOperativeVirtue v"
    with assms(1) have "derives v grace" by blast
    from this assms(2) show "grace \<noteq> v" by (rule the_light_of_grace_differs_from_the_virtues_derived_from_it)
  qed
  from distinct assms(3,4) show ?thesis by blast
qed

end
