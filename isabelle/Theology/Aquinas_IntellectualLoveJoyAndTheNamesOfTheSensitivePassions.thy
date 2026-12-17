theory Aquinas_IntellectualLoveJoyAndTheNamesOfTheSensitivePassions
  imports Aquinas_TheSheepsEstimateTheOrderOfCounselAndFreeJudgment
begin

lemma a_faculty_genuinely_belonging_to_demons_by_nature_would_belong_to_an_angel_of_the_same_nature:
  fixes fallen holy :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and sensoryAppetite :: "'person \<Rightarrow> bool"
  assumes "nature fallen = nature holy"
    "\<forall> x y. nature x = nature y \<longrightarrow> sensoryAppetite x \<longrightarrow> sensoryAppetite y"
  shows "(sensoryAppetite fallen \<longrightarrow> sensoryAppetite holy) \<and> (\<not> sensoryAppetite holy \<longrightarrow> \<not> sensoryAppetite fallen)"
  using assms by blast

lemma attributing_acts_named_joy_or_fear_yields_a_sensitive_faculty_only_under_their_univocal_passional_reading:
  fixes spirit :: "'person"
    and anger :: "'kind"
    and attributed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and passional :: "'kind \<Rightarrow> bool"
    and sensitive :: "'person \<Rightarrow> bool"
  assumes "attributed spirit anger"
    "\<forall> a p. attributed a p \<longrightarrow> passional p"
    "\<forall> a p. attributed a p \<longrightarrow> passional p \<longrightarrow> sensitive a"
  shows "sensitive spirit \<and> (\<exists> p. attributed spirit p \<and> passional p)"
  using assms by blast

lemma locating_a_virtue_in_a_sensitive_power_of_a_human_agent_does_not_locate_its_analogue_in_the_same_power_of_every_agent:
  fixes human angel :: "'person"
    and calledFortitude regulatesFear :: "'person \<Rightarrow> bool"
  assumes "calledFortitude human \<and> regulatesFear human"
    "calledFortitude angel \<and> \<not> regulatesFear angel"
  shows "human \<noteq> angel \<and> \<not> (\<forall> x. calledFortitude x \<longrightarrow> regulatesFear x)"
  using assms by metis

lemma an_appetite_that_essentially_operates_through_a_sensory_organ_cannot_be_an_intrinsic_faculty_of_an_incorporeal_angel:
  fixes angel :: "'person"
    and irascible concupiscible :: "'kind"
    and sensory :: "'kind \<Rightarrow> bool"
    and belongs organIn :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sensory irascible \<and> sensory concupiscible"
    "\<forall> f x. sensory f \<longrightarrow> belongs f x \<longrightarrow> organIn f x"
    "\<forall> f. \<not> organIn f angel"
  shows "\<not> belongs irascible angel \<and> \<not> belongs concupiscible angel"
  using no_angelic_sensory_power_operating_through_an_organ[where angel=angel and sensory=sensory and belongsTo=belongs and organIn=organIn] assms by blast

lemma the_common_account_of_color_assigns_white_and_black_to_one_visual_power_while_a_color_specific_account_would_separate_them:
  fixes white black :: "'kind"
    and common specific :: "'kind \<Rightarrow> 'person"
  assumes "white \<noteq> black"
    "common white = common black"
    "\<forall> x y. specific x = specific y \<longrightarrow> x = y"
  shows "common white = common black \<and> specific white \<noteq> specific black \<and> \<not> (\<forall> x y. common x = common y \<longrightarrow> x = y)"
  using assms by blast

lemma the_same_rational_appetite_can_reach_a_pleasing_good_and_an_arduous_good_under_the_common_account_of_goodness:
  fixes pleasant arduous :: "'kind"
    and will :: "'person"
    and good :: "'kind \<Rightarrow> bool"
    and faculty :: "'kind \<Rightarrow> 'person"
    and sensedAs :: "'kind \<Rightarrow> 'kind"
  assumes "good pleasant \<and> good arduous"
    "\<forall> x. good x \<longrightarrow> faculty x = will"
    "sensedAs pleasant \<noteq> sensedAs arduous"
  shows "(faculty pleasant = will \<and> faculty arduous = will) \<and> \<not> (\<forall> x y. sensedAs x \<noteq> sensedAs y \<longrightarrow> faculty x \<noteq> faculty y)"
  using assms by metis

lemma similar_effects_allow_a_shared_anger_name_without_implying_one_internal_passion_in_every_agent_named:
  fixes embodied incorporeal :: "'person"
    and effect calledAngry passion :: "'person \<Rightarrow> bool"
  assumes "effect embodied \<and> effect incorporeal"
    "\<forall> x. effect x \<longrightarrow> calledAngry x"
    "passion embodied \<and> \<not> passion incorporeal"
  shows "(calledAngry embodied \<and> calledAngry incorporeal) \<and> \<not> (\<forall> x. calledAngry x \<longrightarrow> passion x)"
  using assms by blast

lemma the_rest_of_a_will_in_a_good_it_has_and_the_willing_of_anothers_good_can_supply_joy_and_love_without_a_sensitive_passion:
  fixes angel beneficiary :: "'person"
    and gift :: "'kind"
    and willsFor :: "'person \<Rightarrow> 'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and restsIn holds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and loves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and rejoices hasPassion :: "'person \<Rightarrow> bool"
  assumes "willsFor angel gift beneficiary"
    "restsIn angel gift \<and> holds angel gift"
    "\<forall> a g p. willsFor a g p \<longrightarrow> loves a p"
    "\<forall> a g. restsIn a g \<longrightarrow> holds a g \<longrightarrow> rejoices a"
    "\<not> hasPassion angel"
  shows "(loves angel beneficiary \<and> rejoices angel) \<and> \<not> (\<forall> p. rejoices p \<longrightarrow> hasPassion p)"
  using assms by blast

lemma the_three_actions_in_augustines_question_would_refute_a_universal_inference_from_punishing_helping_or_protecting_to_the_corresponding_passion:
  fixes punishment relief protection :: "'kind"
    and exercises correspondingPassion :: "'kind \<Rightarrow> bool"
  assumes "exercises punishment \<and> exercises relief \<and> exercises protection"
  shows "(\<not> correspondingPassion punishment \<longrightarrow> \<not> (\<forall> x. exercises x \<longrightarrow> correspondingPassion x)) \<and> (\<not> correspondingPassion relief \<longrightarrow> \<not> (\<forall> x. exercises x \<longrightarrow> correspondingPassion x)) \<and> (\<not> correspondingPassion protection \<longrightarrow> \<not> (\<forall> x. exercises x \<longrightarrow> correspondingPassion x))"
  using assms by blast

lemma the_divine_good_and_a_sense_pleasure_have_different_formal_ranges_for_charity_and_for_sensitive_desire:
  fixes divine :: "'kind"
    and sensible charity hope concupiscible irascible :: "'kind \<Rightarrow> bool"
  assumes "charity divine \<and> hope divine"
    "\<not> sensible divine"
    "\<forall> x. concupiscible x \<longrightarrow> sensible x"
    "\<forall> x. irascible x \<longrightarrow> sensible x"
  shows "(charity divine \<and> \<not> concupiscible divine) \<and> (hope divine \<and> \<not> irascible divine)"
  using assms by blast

lemma temperance_and_fortitude_in_the_intellectual_sense_do_not_require_sensory_desire_fear_or_daring_to_be_regulated:
  fixes angel :: "'person"
    and passion humanTemperance humanFortitude measured firm :: "'person \<Rightarrow> bool"
  assumes "\<not> passion angel"
    "\<forall> a. humanTemperance a \<longrightarrow> passion a"
    "\<forall> a. humanFortitude a \<longrightarrow> passion a"
    "measured angel \<and> firm angel"
  shows "(\<not> humanTemperance angel \<and> \<not> humanFortitude angel) \<and> (measured angel \<and> firm angel)"
  using assms by blast

end
