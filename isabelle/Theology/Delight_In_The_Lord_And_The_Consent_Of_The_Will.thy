theory Delight_In_The_Lord_And_The_Consent_Of_The_Will
  imports Moral_Delight Moral_Passivity
begin

lemma the_command_to_delight_in_the_lord_requires_a_power_whose_object_can_be_god:
  assumes "enjoined god" "\<And>g. enjoined g \<Longrightarrow> possible g"
    "\<And>g. possible g \<Longrightarrow> sensory g \<or> intellectual g" "\<not> sensory god"
  shows "possible god \<and> intellectual god"
  using assms by blast

lemma a_contemplative_pleasure_is_consistent_with_both_readings_of_the_rhetoric:
  shows "\<exists>(pleasure::bool \<Rightarrow> bool) sensory apprehended. (\<forall>a. pleasure a \<longrightarrow> apprehended a) \<and>
    (\<forall>a. pleasure a \<and> sensory a \<longrightarrow> apprehended a) \<and>
    (pleasure False \<and> sensory False) \<and> (pleasure True \<and> \<not> sensory True)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ "\<lambda>_. True"]) simp

lemma a_will_at_rest_in_a_known_good_can_rejoice_without_a_proper_bodily_passion:
  assumes attained: "known will \<and> rests will"
    and consent: "\<forall>a. known a \<longrightarrow> rests a \<longrightarrow> joy a"
    and immaterial: "\<not> organ will" and organicSense: "organ sense"
    and body: "\<forall>a. bodily a \<longrightarrow> organ a"
    and strict: "\<forall>a. strictPassion a \<longrightarrow> organ a"
  shows "joy will \<and> \<not> bodily will \<and> \<not> strictPassion will"
proof -
  have j: "joy will \<and> \<not> bodily will"
    by (rule joy_in_intellectual_appetite[OF attained consent immaterial body])
  have p: "organ sense \<and> \<not> strictPassion will"
    by (rule proper_passion_requires_an_organic_change[OF immaterial organicSense strict])
  from j p show ?thesis by blast
qed

lemma consent_in_desire_can_precede_attainment_while_consent_in_joy_includes_it:
  shows "\<exists>(consents::bool \<Rightarrow> bool) possesses seeks enjoys.
    (\<forall>t. seeks t \<longleftrightarrow> consents t \<and> \<not> possesses t) \<and>
    (\<forall>t. enjoys t \<longleftrightarrow> consents t \<and> possesses t) \<and>
    seeks False \<and> enjoys True \<and> \<not> (\<forall>t. consents t \<longrightarrow> possesses t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ Not], rule exI[of _ id]) auto

lemma a_human_can_share_one_delight_with_an_animal_and_another_with_an_angel:
  shows "\<exists>(human::bool \<Rightarrow> bool) animal angel.
    (\<forall>k. animal k \<longrightarrow> human k) \<and> (\<forall>k. angel k \<longrightarrow> human k) \<and>
    (\<exists>k. animal k \<and> \<not> angel k) \<and> (\<exists>k. angel k \<and> \<not> animal k) \<and>
    \<not> (\<forall>k. human k \<longrightarrow> animal k)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ id]) auto

lemma one_rational_judgment_can_move_two_powers_under_distinct_conditions:
  assumes "known part \<and> known universal" "applies part" "\<not> applies universal"
    "\<And>j. known j \<Longrightarrow> wills j" "\<And>j. senses j \<longleftrightarrow> known j \<and> applies j"
  shows "(wills part \<and> senses part) \<and> (wills universal \<and> \<not> senses universal) \<and> wills \<noteq> senses"
  using assms by auto

end
