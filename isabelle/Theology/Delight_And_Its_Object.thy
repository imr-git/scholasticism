theory Delight_And_Its_Object
  imports Moral_Conditions Apprehension_And_Fruition
begin

lemma payment_of_one_entire_reward_can_entail_repose_without_a_second_payment:
  fixes p :: "'p" and vision :: "'g" and awarded :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and rests delights :: "'p \<Rightarrow> bool"
  assumes "awarded p vision" "\<And>g. awarded p g \<Longrightarrow> g = vision"
    "\<And>x. awarded x vision \<Longrightarrow> rests x" "\<And>x. rests x \<Longrightarrow> delights x"
  shows "delights p \<and> \<not> (\<exists>g. awarded p g \<and> g \<noteq> vision)" using assms by blast

lemma vision_entails_its_joy_and_excludes_a_lack_of_that_joy:
  fixes p :: "'p" and sees rests rejoices lacksJoy :: "'p \<Rightarrow> bool"
  assumes "sees p" "\<And>x. sees x \<Longrightarrow> rests x" "\<And>x. rests x \<Longrightarrow> rejoices x" "\<And>x. lacksJoy x \<Longrightarrow> \<not> rejoices x"
  shows "rejoices p \<and> \<not> lacksJoy p" using assms by blast

lemma pleasure_proper_to_an_operation_and_a_distracting_pleasure_have_distinct_effects:
  fixes own rival :: "'j" and act :: "'a"
    and enjoysIn drawsAway sustains hinders attentive perseveres :: "'j \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "enjoysIn own act" "drawsAway rival act" "\<And>j a. enjoysIn j a \<Longrightarrow> attentive j a \<and> perseveres j a"
    "\<And>j a. attentive j a \<Longrightarrow> perseveres j a \<Longrightarrow> sustains j a" "\<And>j a. drawsAway j a \<Longrightarrow> hinders j a"
    "\<And>j a. sustains j a \<Longrightarrow> \<not> hinders j a"
  shows "sustains own act \<and> hinders rival act \<and> own \<noteq> rival \<and> \<not> (\<forall>j. hinders j act)" using assms by blast

lemma contrariety_to_practical_reason_can_affect_prudent_estimation_more_than_speculation:
  fixes j :: "'j" and sensual opposesReason :: "'j \<Rightarrow> bool" and practicalLoss speculativeLoss :: "'j \<Rightarrow> nat"
  assumes "sensual j" "opposesReason j" "\<And>x. sensual x \<Longrightarrow> opposesReason x \<Longrightarrow> speculativeLoss x < practicalLoss x"
  shows "practicalLoss j \<noteq> speculativeLoss j \<and> \<not> (\<forall>x. practicalLoss x \<le> speculativeLoss x)"
  using assms by (metis less_irrefl not_less)

lemma augustines_joy_in_truth_requires_an_intentional_object:
  fixes p :: "'p" and happy :: "'p \<Rightarrow> bool" and rejoices :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and trueGood :: "'g \<Rightarrow> bool"
  assumes "\<And>x. happy x \<Longrightarrow> \<exists>g. trueGood g \<and> rejoices x g" "\<And>g. rejoices p g \<Longrightarrow> \<not> trueGood g"
  shows "\<not> happy p" using assms by blast

lemma necessary_accompaniment_can_follow_the_operation_which_explains_it:
  fixes p :: "'p" and vision joy :: "'a" and happy possesses rests delights :: "'p \<Rightarrow> bool" and explains :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes attainment: "\<forall>x. happy x \<longrightarrow> possesses x" and good: "\<forall>x. possesses x \<longrightarrow> rests x" and repose: "\<forall>x. rests x \<longrightarrow> delights x"
    and blessed: "happy p" and cause: "explains vision joy" and strict: "\<forall>x y. explains x y \<longrightarrow> \<not> explains y x"
  shows "delights p \<and> (\<forall>x. \<not> delights x \<longrightarrow> \<not> happy x) \<and> \<not> explains joy vision \<and> vision \<noteq> joy"
proof -
  have following: "\<And>x. happy x \<Longrightarrow> delights x"
    by (rule delight_accompanies_happiness[OF attainment good repose])
  have priority: "\<not> explains joy vision \<and> vision \<noteq> joy"
    using cause strict by blast
  show ?thesis using blessed following priority by blast
qed

lemma a_consequent_perfection_of_an_operation_need_not_constitute_its_species:
  fixes act grace :: "'a" and perfects follows constitutes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "perfects grace act" "follows grace act" "\<And>x y. constitutes x y \<Longrightarrow> \<not> follows x y"
  shows "perfects grace act \<and> \<not> constitutes grace act \<and> \<not> (\<forall>x y. perfects x y \<longrightarrow> constitutes x y)" using assms by blast

lemma an_animals_incentive_and_the_institution_of_that_incentive_have_different_ends:
  fixes act pleasure :: "'a" and pursuedFor institutedFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "pursuedFor act pleasure" "institutedFor pleasure act" "\<And>x y. institutedFor x y \<Longrightarrow> \<not> institutedFor y x"
  shows "pursuedFor act pleasure \<and> institutedFor pleasure act \<and> \<not> (\<forall>x y. pursuedFor x y \<longrightarrow> institutedFor x y)" using assms by blast

lemma the_rank_of_charity_over_faith_requires_a_rank_preserving_correspondence:
  shows "\<exists>corresponds :: bool \<Rightarrow> bool. \<exists>higher :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>x y. corresponds x = corresponds y \<longrightarrow> x = y) \<and> higher True False \<and> \<not> higher (corresponds True) (corresponds False)"
  by (rule exI[of _ Not], rule exI[of _ "\<lambda>x y. x \<and> \<not> y"], auto)

lemma the_causal_maxim_places_vision_above_the_repose_it_explains:
  fixes vision joy :: "'a" and explains better :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes cause: "explains vision joy" and strict: "\<forall>x y. explains x y \<longrightarrow> \<not> explains y x"
    and maxim: "\<And>x y. explains x y \<Longrightarrow> better x y"
  shows "better vision joy \<and> \<not> explains joy vision \<and> vision \<noteq> joy"
  using vision_explains_repose[OF cause strict] maxim[OF cause] by blast

lemma repose_as_an_elicited_act_cannot_replace_the_good_as_first_object:
  fixes good rest :: "'g" and elicited :: "'g \<Rightarrow> bool" and objectPrior :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes object: "\<And>a. elicited a \<Longrightarrow> \<exists>x. objectPrior x a" and first: "\<not> (\<exists>x. objectPrior x good)" and act: "elicited rest"
  shows "rest \<noteq> good \<and> (\<exists>x. objectPrior x rest)"
  using the_first_object_of_a_power_cannot_be_its_elicited_act_under_the_order_of_objects[where elicited=elicited and prior=objectPrior and end_good=good, OF object first] act object by blast

lemma charity_rejoices_in_the_same_beloved_good_that_vision_makes_present:
  fixes p :: "'p" and g :: "'g" and loves sees present rejoices :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "loves p g" "sees p g" "\<And>x a. sees x a \<Longrightarrow> present x a" "\<And>x a. loves x a \<Longrightarrow> present x a \<Longrightarrow> rejoices x a"
    "\<And>x a. rejoices x a \<Longrightarrow> present x a"
  shows "present p g \<and> rejoices p g \<and> (\<forall>x a. \<not> present x a \<longrightarrow> \<not> rejoices x a)" using assms by blast

lemma cooccurrence_in_every_state_cannot_select_the_explanatory_direction:
  shows "\<exists>occurs first second :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>s. occurs s True \<longleftrightarrow> occurs s False) \<and> occurs True True \<and> \<not> occurs False True \<and>
    first True False \<and> \<not> first False True \<and> second False True \<and> \<not> second True False"
  by (rule exI[of _ "\<lambda>s _. s"], rule exI[of _ "\<lambda>x y. x \<and> \<not> y"], rule exI[of _ "\<lambda>x y. \<not> x \<and> y"], simp)

lemma a_good_apprehended_without_a_pleasant_sensible_presentation_separates_two_criteria:
  fixes g :: "'g" and good pleasantAsSensed intellectuallyEligible sensiblyEligible :: "'g \<Rightarrow> bool"
  assumes "good g" "\<not> pleasantAsSensed g" "\<And>x. good x \<Longrightarrow> intellectuallyEligible x" "\<And>x. sensiblyEligible x \<Longrightarrow> pleasantAsSensed x"
  shows "intellectuallyEligible g \<and> \<not> sensiblyEligible g \<and> \<not> (\<forall>x. intellectuallyEligible x \<longrightarrow> sensiblyEligible x)"
  using assms by blast

end
