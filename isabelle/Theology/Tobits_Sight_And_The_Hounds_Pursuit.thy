theory Tobits_Sight_And_The_Hounds_Pursuit
  imports Moral_Delight Aquinas_VitalPowers
begin

lemma the_loss_of_light_need_not_remove_the_good_received_through_touch:
  shows "\<exists>(seesLight::bool \<Rightarrow> bool) enjoysSeeing enjoysFood.
    (\<forall>t. enjoysSeeing t \<longleftrightarrow> seesLight t) \<and> enjoysSeeing True \<and> \<not> seesLight False \<and>
    \<not> enjoysSeeing False \<and> enjoysFood False"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) simp

lemma a_reversal_between_the_order_of_knowledge_and_that_of_conservation_excludes_one_ranking:
  assumes distinctions: "wins knowledge sight touch" and conservation: "wins preservation touch sight"
    and asym: "\<forall>r p q. wins r p q \<longrightarrow> \<not> wins r q p"
  shows "knowledge \<noteq> preservation \<and> \<not> (\<exists>ranking. \<forall>r p q. wins r p q \<longleftrightarrow> ranking p q)"
proof -
  have different: "knowledge \<noteq> preservation"
    by (rule sight_and_touch_under_distinct_aspects[OF distinctions conservation asym])
  from different distinctions conservation asym show ?thesis by blast
qed

lemma the_scent_of_the_hare_can_attract_the_hound_only_for_the_food_it_signifies:
  shows "\<exists>(pursuesScent::bool \<Rightarrow> bool) expectsFood (savourForItsOwnSake::bool).
    (\<forall>t. pursuesScent t \<longleftrightarrow> expectsFood t) \<and> pursuesScent True \<and>
    \<not> pursuesScent False \<and> \<not> savourForItsOwnSake"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ False]) simp

lemma seeing_the_beloved_can_begin_a_pursuit_whose_end_is_still_unattained:
  assumes "earlier sight pursuit" "earlier pursuit pleasure" "initiates sight pursuit"
    "endOf pleasure pursuit" "\<And>x y z. earlier x y \<Longrightarrow> earlier y z \<Longrightarrow> earlier x z"
    "\<And>x. \<not> earlier x x"
  shows "initiates sight pursuit \<and> endOf pleasure pursuit \<and> sight \<noteq> pleasure \<and> \<not> earlier pleasure pursuit"
  using assms by (metis)

lemma the_common_capacity_to_be_warmed_does_not_make_a_stone_capable_of_tactile_delight:
  assumes hot: "warmed stone" and inanimate: "\<not> intentional stone"
    and reception: "\<forall>a. senses a \<longrightarrow> intentional a" and awareness: "\<And>a. enjoys a \<Longrightarrow> senses a"
  shows "warmed stone \<and> \<not> senses stone \<and> \<not> enjoys stone"
proof -
  have h: "warmed stone \<and> \<not> senses stone"
    by (rule incidental_heating_does_not_amount_to_sensing_heat[where stone=stone and warmed=warmed and receivesIntentionally=intentional and sensesHeat=senses, OF hot inanimate reception])
  from h awareness show ?thesis by blast
qed

lemma a_further_visible_difference_can_explain_choice_of_looking_for_the_sake_of_learning:
  assumes sound: "heard first = heard second" and colour: "seen first \<noteq> seen second"
  shows "first \<noteq> second \<and> \<not> (\<exists>infer. \<forall>x. seen x = infer (heard x))"
  using sound colour by metis

end
