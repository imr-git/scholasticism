theory The_Johannine_Division_And_The_Order_Of_Passion_To_Choice
  imports Weakness_Cain_And_The_Two_Directions_Of_Love
begin

lemma taking_cupiditas_as_the_only_root_would_exclude_pride_if_cupiditas_were_in_every_case_confined_to_possessions:
  fixes pride :: "'p"
    and desireForPossessions root :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. root p \<longrightarrow> desireForPossessions p"
    "\<not> desireForPossessions pride"
  shows "\<not> root pride"
  using assms by blast

lemma desire_for_excellence_can_be_cupiditas_in_the_general_sense_while_remembering_that_avarice_is_a_particular_vice:
  fixes pride :: "'p"
    and seeksGood generalCupidity avarice :: "'p \<Rightarrow> bool"
  assumes "seeksGood pride \<and> \<not> avarice pride"
    "\<forall> p. seeksGood p \<longrightarrow> generalCupidity p"
  shows "(generalCupidity pride \<and> \<not> avarice pride) \<and> \<not> (\<forall> p. generalCupidity p \<longrightarrow> avarice p)"
  using assms by blast

lemma the_visual_occasion_of_the_elders_disordered_desire_would_collapse_the_two_classes_only_if_the_sense_that_arouses_desire_defined_its_object:
  fixes elder :: "'p"
    and seesBeauty flesh classifiedEyes :: "'p \<Rightarrow> bool"
  assumes "seesBeauty elder \<and> flesh elder"
    "\<forall> p. seesBeauty p \<longrightarrow> classifiedEyes p"
  shows "\<exists> p. flesh p \<and> classifiedEyes p"
  using assms by blast

lemma seeing_a_beautiful_object_can_arouse_bodily_desire_while_the_pleasure_sought_remains_different_from_the_act_of_looking:
  fixes bodily curious :: "'a"
    and occasionedBySight seeksApprehension seeksTouch eyes :: "'a \<Rightarrow> bool"
  assumes "occasionedBySight bodily \<and> seeksTouch bodily \<and> \<not> seeksApprehension bodily"
    "occasionedBySight curious \<and> seeksApprehension curious"
    "\<forall> a. eyes a \<longleftrightarrow> seeksApprehension a"
  shows "((seeksTouch bodily \<and> \<not> eyes bodily) \<and> eyes curious) \<and> \<not> (\<forall> a. occasionedBySight a \<longrightarrow> eyes a)"
  using assms by blast

lemma classifying_every_sensory_pleasure_by_its_own_input_would_require_a_separate_head_for_hearing:
  fixes hearing :: "'s"
    and affordsPleasure ownClass :: "'s \<Rightarrow> bool"
  assumes "affordsPleasure hearing"
    "\<forall> s. affordsPleasure s \<longrightarrow> ownClass s"
  shows "ownClass hearing"
  using assms by blast

lemma the_use_of_seeing_for_knowledge_obtained_through_hearing_does_not_turn_hearing_into_literal_sight:
  fixes hearing sight :: "'s"
    and apprehends calledSeeing :: "'s \<Rightarrow> bool"
  assumes "apprehends hearing"
    "\<forall> s. apprehends s \<longrightarrow> calledSeeing s"
    "hearing \<noteq> sight"
  shows "(calledSeeing hearing \<and> hearing \<noteq> sight) \<and> \<not> (\<forall> s. calledSeeing s \<longrightarrow> s = sight)"
  using assms by blast

lemma a_division_listing_only_pursued_goods_would_omit_fear_if_every_motive_required_a_separate_immediate_entry:
  fixes fear :: "'m"
    and averts pursues listed :: "'m \<Rightarrow> bool"
  assumes "averts fear \<and> \<not> pursues fear"
    "\<forall> m. listed m \<longrightarrow> pursues m"
  shows "averts fear \<and> \<not> listed fear"
  using assms by blast

lemma flight_from_a_threat_can_come_under_a_division_of_pursued_goods_through_the_good_whose_loss_is_feared:
  fixes fear :: "'m"
    and good :: "'g"
    and fearsLossOf :: "'m \<Rightarrow> 'g \<Rightarrow> bool"
    and includedGood :: "'g \<Rightarrow> bool"
    and accountedFor :: "'m \<Rightarrow> bool"
  assumes "fearsLossOf fear good"
    "includedGood good"
    "\<forall> m g. fearsLossOf m g \<longrightarrow> includedGood g \<longrightarrow> accountedFor m"
  shows "(\<exists> g. fearsLossOf fear g \<and> includedGood g) \<and> accountedFor fear"
  using assms by blast

lemma the_two_johannine_passages_supply_different_premises_for_the_threefold_classification_of_disordered_worldliness:
  fixes fault worldly flesh eyes pride :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> worldly a"
    "\<forall> a. worldly a \<longrightarrow> flesh a \<or> eyes a \<or> pride a"
  shows "\<forall> a. fault a \<longrightarrow> flesh a \<or> eyes a \<or> pride a"
  using assms by blast

lemma the_threefold_division_of_arduous_and_unqualified_goods_admits_two_readings_of_what_the_eyes_desire:
  fixes act curious acquisitive :: "'a"
    and bodily imagined arduous flesh eyes pride seeksKnowing seeksThings :: "'a \<Rightarrow> bool"
  assumes "bodily act \<or> imagined act \<or> arduous act"
    "\<forall> a. bodily a \<longrightarrow> flesh a"
    "\<forall> a. imagined a \<longrightarrow> eyes a"
    "\<forall> a. arduous a \<longrightarrow> pride a"
    "seeksKnowing curious \<and> seeksThings acquisitive"
    "\<forall> a. seeksKnowing a \<longrightarrow> eyes a"
    "\<forall> a. seeksThings a \<longrightarrow> eyes a"
  shows "(flesh act \<or> eyes act \<or> pride act) \<and> (eyes curious \<and> eyes acquisitive)"
proof -
 note t = the_threefold_division_follows_the_good_sought[where bodily=bodily and imagined=imagined and arduous=arduous and flesh=flesh and eyes=eyes and pride=pride and a=act, OF assms(1-4)]
 from t assms(5-7) show ?thesis by blast
qed

lemma the_heat_analogy_yields_increased_gravity_only_if_blaming_an_act_scales_as_a_direct_effect_of_impulse:
  fixes weaker stronger :: "'a"
    and impulse gravity :: "'a \<Rightarrow> nat"
  assumes "impulse weaker < impulse stronger"
    "\<forall> x y. impulse x < impulse y \<longrightarrow> gravity x < gravity y"
  shows "gravity weaker < gravity stronger"
  using assms by blast

lemma greater_pull_toward_the_desired_object_can_coexist_with_less_fully_voluntary_aversion_from_the_last_end:
  fixes weaker stronger :: "'a"
    and impulse gravity :: "'a \<Rightarrow> nat"
  assumes "impulse weaker < impulse stronger"
    "gravity stronger < gravity weaker"
  shows "(impulse weaker < impulse stronger \<and> gravity stronger < gravity weaker) \<and> \<not> (\<forall> x y. impulse x < impulse y \<longrightarrow> gravity x < gravity y)"
  using assms by (metis less_asym)

lemma the_example_of_helping_the_poor_from_mercy_bears_on_wrong_passion_only_if_good_and_bad_passions_stand_in_the_same_order_to_choice:
  fixes mercy disordered :: "'p"
    and increasesPraise increasesBlame analogous :: "'p \<Rightarrow> bool"
  assumes "increasesPraise mercy"
    "\<forall> p q. increasesPraise p \<longrightarrow> analogous q \<longrightarrow> increasesBlame q"
    "analogous disordered"
  shows "increasesBlame disordered"
  using assms by blast

lemma emotion_following_the_judgment_of_mercy_and_emotion_preempting_that_judgment_have_different_bearings_on_the_praise_of_assistance:
  fixes considered impulsive :: "'a"
    and aids followsJudgment preempts fullPraise :: "'a \<Rightarrow> bool"
  assumes "(aids considered \<and> followsJudgment considered) \<and> (aids impulsive \<and> preempts impulsive)"
    "\<forall> a. followsJudgment a \<longrightarrow> fullPraise a"
    "\<forall> a. preempts a \<longrightarrow> \<not> fullPraise a"
  shows "(fullPraise considered \<and> \<not> fullPraise impulsive) \<and> \<not> (\<forall> a. aids a \<longrightarrow> fullPraise a)"
  using assms by blast

lemma equating_the_force_of_motion_with_intensity_of_a_freely_rational_choice_would_make_passional_impulse_an_aggravation:
  fixes act :: "'a"
    and incited intense aggravates :: "'a \<Rightarrow> bool"
  assumes "incited act"
    "\<forall> a. incited a \<longrightarrow> intense a"
    "\<forall> a. intense a \<longrightarrow> aggravates a"
  shows "aggravates act"
  using assms by blast

lemma a_strong_motion_of_will_caused_by_passion_need_not_be_as_much_its_own_as_one_arising_from_deliberate_judgment:
  fixes excited reasoned :: "'a"
    and intense attributableToJudgment :: "'a \<Rightarrow> bool"
  assumes "intense excited \<and> intense reasoned"
    "\<not> attributableToJudgment excited \<and> attributableToJudgment reasoned"
  shows "(intense excited \<and> \<not> attributableToJudgment excited) \<and> (intense reasoned \<and> attributableToJudgment reasoned) \<and> excited \<noteq> reasoned"
  using assms by metis

lemma the_counterauthority_compares_people_overcome_under_more_and_less_severe_temptation:
  fixes greater lesser :: "'a"
    and temptation blame :: "'a \<Rightarrow> nat"
  assumes "temptation lesser < temptation greater"
    "\<forall> x y. temptation x < temptation y \<longrightarrow> blame y < blame x"
  shows "blame greater < blame lesser \<and> greater \<noteq> lesser"
  using assms by (metis less_irrefl)

lemma the_same_name_passion_can_refer_to_an_impulse_reducing_voluntary_control_or_to_the_overflow_of_an_already_intense_choice:
  fixes prior subsequent :: "'a"
    and diminishes manifests mitigates signifies :: "'a \<Rightarrow> bool"
  assumes "diminishes prior"
    "manifests subsequent"
    "\<forall> a. diminishes a \<longrightarrow> mitigates a"
    "\<forall> a. manifests a \<longrightarrow> signifies a"
    "\<not> mitigates subsequent"
  shows "(mitigates prior \<and> signifies subsequent) \<and> \<not> (\<forall> a. signifies a \<longrightarrow> mitigates a)"
proof -
 note r = the_order_of_passion_to_choice_changes_its_significance[where diminishesControl=diminishes and manifestsChoice=manifests and mitigates=mitigates and indicatesIntensity=signifies and antecedent=prior and consequent=subsequent, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

end
