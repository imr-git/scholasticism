theory What_The_Injured_Person_Perceives
  imports Moral_Delight Moral_Sorrow Moral_Passivity Lombard_First_Evil_And_Privation_Arguments Lombard_Passibility_And_Four_States_Arguments
begin

lemma an_unnoticed_harm_and_a_noticed_indifferent_event_supply_two_distinct_failures_of_sufficiency:
  assumes conditions: "\<forall>p e. pain p e \<longrightarrow> senses p e \<and> harmful p e"
    and unfelt: "harmful who injury \<and> \<not> senses who injury" and noticed: "senses who neutral \<and> \<not> harmful who neutral"
  shows "(harmful who injury \<and> \<not> pain who injury) \<and> (senses who neutral \<and> \<not> pain who neutral)"
proof -
  have first: "\<not> pain who injury" by (rule pain_requires_apprehended_injury[OF conditions conjunct2[OF unfelt]])
  from first unfelt noticed conditions show ?thesis by blast
qed

lemma the_bodily_cause_of_one_pain_is_compatible_with_distress_before_the_wound:
  assumes anticipation: "distress before \<and> \<not> bodily before" and wound: "bodily after" and bearer: "\<forall>t. bodily t \<longrightarrow> distress t"
  shows "before \<noteq> after \<and> distress after \<and> \<not> (\<forall>t. distress t \<longrightarrow> bodily t)"
  using sorrow_before_a_bodily_wound_explains_the_one_way_dependence_of_bodily_pain_on_the_soul[OF anticipation wound bearer] by blast

lemma felt_loss_in_a_surviving_nature_can_concern_a_good_distinct_from_what_still_remains:
  assumes wound: "harm" and harmless: "(\<forall>g. before g \<longrightarrow> after g) \<longrightarrow> \<not> harm" and survival: "\<exists>g. after g"
    and resistance: "\<And>g. before g \<Longrightarrow> \<not> after g \<Longrightarrow> perceived g \<Longrightarrow> grieved g"
  shows "\<exists>lost remains. (perceived lost \<longrightarrow> grieved lost) \<and> \<not> after lost \<and> after remains \<and> lost \<noteq> remains"
  using corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good[OF wound harmless survival] resistance by blast

lemma grasp_of_the_loss_by_the_sufferer_and_the_organic_condition_delimit_the_proper_passion:
  assumes noticed: "requiresOwnApprehension felt" and faculty: "\<And>f. requiresOwnApprehension f \<Longrightarrow> intellect f \<or> sensitive f"
    and naturalOrder: "\<And>f. natural f \<Longrightarrow> \<not> requiresOwnApprehension f" and sense: "sensitive feeling"
    and movement: "\<And>f. sensitive f \<Longrightarrow> passion f" and immaterial: "\<not> organ will"
    and bodily: "organ feeling" and proper: "\<forall>f. passion f \<longrightarrow> organ f"
  shows "((intellect felt \<or> sensitive felt) \<and> \<not> natural felt) \<and> passion feeling \<and> \<not> passion will"
  using proper_passion_requires_an_organic_change[OF immaterial bodily proper] noticed faculty naturalOrder sense movement by blast

lemma reversing_grief_and_joy_in_the_verse_preserves_the_inventory_of_the_four_affections:
  "([0,1,2,3]::nat list) \<noteq> [0,1,3,2] \<and>
    (\<forall>x::nat. x < 4 \<longrightarrow> ((x \<in> set [0,1,2,3]) = (x \<in> set [0,1,3,2]))) \<and>
    ((2::nat) \<in> set [0,1,3,2])"
  by auto

lemma pauls_distress_can_receive_both_names_while_an_exterior_pain_is_outside_the_species:
  assumes testimony: "sorrow paul" and kind: "\<forall>a. sorrow a \<longrightarrow> pain a \<and> interior a" and contact: "pain touch" and exterior: "\<not> interior touch"
  shows "(sorrow paul \<and> pain paul) \<and> (\<forall>a. sorrow a \<longrightarrow> pain a) \<and> \<not> (\<forall>a. pain a \<longrightarrow> sorrow a)"
  using sorrow_is_a_species_of_pain[OF kind contact exterior] testimony by blast

lemma repentance_and_anxiety_can_have_different_times_as_objects_of_a_present_sorrow:
  fixes occurs :: "'e \<Rightarrow> nat"
  assumes "occurs yesterday < now" "now < occurs tomorrow" "reflects yesterday" "reflects tomorrow"
    "\<And>e. reflects e \<Longrightarrow> grieves e" "\<And>e. externalSense e \<Longrightarrow> occurs e = now"
  shows "(grieves yesterday \<and> \<not> externalSense yesterday) \<and> (grieves tomorrow \<and> \<not> externalSense tomorrow)"
  using assms by auto

lemma sensitive_pleasure_and_interior_sorrow_can_each_extend_beyond_the_objects_of_tactile_pain:
  assumes "pleases melody \<and> \<not> harmsBody melody" "grieves report \<and> \<not> harmsBody report" "\<And>e. tactilePain e \<Longrightarrow> harmsBody e"
  shows "(\<exists>e. pleases e \<and> \<not> tactilePain e) \<and> (\<exists>e. grieves e \<and> \<not> tactilePain e)"
  using assms by blast

lemma the_analogy_between_joy_and_sorrow_preserves_two_distinct_restrictions_on_apprehension:
  assumes pleasure: "pleasant sense" and solelySensitive: "\<not> rational sense" and appraisal: "\<forall>a. joy a \<longrightarrow> rational a"
    and kind: "\<forall>a. sorrow a \<longrightarrow> pain a \<and> interior a" and contact: "pain touch" and immediate: "\<not> interior touch"
  shows "\<not> (\<forall>a. pleasant a \<longrightarrow> joy a) \<and> \<not> (\<forall>a. pain a \<longrightarrow> sorrow a)"
  using pleasure_is_wider_than_joy[where pleasures=pleasant and rationalApproves=rational and rejoices=joy and animal=sense, OF pleasure solelySensitive appraisal] sorrow_is_a_species_of_pain[where pain=pain and interior=interior and sorrow=sorrow and externalSensation=touch, OF kind contact immediate] by blast

lemma an_absent_object_can_distinguish_the_ranges_of_interior_and_exterior_apprehension:
  assumes "\<And>e. externalSense e \<Longrightarrow> interior e" "\<And>e. externalSense e \<Longrightarrow> present e" "interior remembered" "\<not> present remembered"
  shows "(\<forall>e. externalSense e \<longrightarrow> interior e) \<and> (\<exists>e. interior e \<and> \<not> externalSense e) \<and> \<not> (\<forall>e. interior e \<longrightarrow> externalSense e)"
  using assms by blast

end
