theory The_Numbering_Of_The_Ten_Words_And_The_Images_Of_The_Sanctuary
  imports Lombard_Decalogue_And_Veracity_Arguments Natural_Principles_Instruction_And_The_Place_Of_The_Ten_Words
begin

lemma different_virtues_of_faith_and_worship_yield_two_counted_commands_only_if_each_command_has_a_unique_virtue:
  fixes first image :: "'c"
    and faith worship :: "'v"
    and addresses :: "'c \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "addresses first faith \<and> addresses image worship"
    "faith \<noteq> worship"
    "\<forall> c v w. addresses c v \<longrightarrow> addresses c w \<longrightarrow> v = w"
  shows "first \<noteq> image"
  using assms by metis

lemma outward_worship_can_profess_a_faith_already_presupposed_when_the_first_command_is_promulgated:
  fixes worshipper :: "'p"
    and worships approaches believes professes :: "'p \<Rightarrow> bool"
  assumes "worships worshipper"
    "\<forall> p. worships p \<longrightarrow> approaches p"
    "\<forall> p. approaches p \<longrightarrow> believes p"
    "\<forall> p. worships p \<longrightarrow> professes p"
  shows "(believes worshipper \<and> professes worshipper) \<and> \<not> (\<forall> p. worships p \<longrightarrow> \<not> believes p)"
  using assms by blast

lemma the_affirmative_divine_self_identification_and_negative_prohibition_must_be_counted_separately_only_under_a_rule_of_separation_by_grammatical_form:
  fixes profession ban :: "'c"
    and countAs :: "'c \<Rightarrow> 'k"
    and affirmative negative :: "'c \<Rightarrow> bool"
  assumes "affirmative profession \<and> negative ban"
    "\<forall> a n. affirmative a \<longrightarrow> negative n \<longrightarrow> countAs a \<noteq> countAs n"
  shows "countAs profession \<noteq> countAs ban"
  using assms by blast

lemma an_affirmative_and_a_negative_clause_can_express_one_obligation_when_the_required_observance_entails_the_other:
  fixes obeysAffirmative obeysNegative :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. obeysAffirmative p \<longrightarrow> obeysNegative p"
  shows "\<forall> p. (obeysAffirmative p \<and> obeysNegative p) \<longleftrightarrow> obeysAffirmative p"
  using assms by blast

lemma pauls_singular_reference_to_coveting_excludes_two_prohibitions_only_if_the_common_name_determines_the_whole_count:
  fixes spouse goods :: "'a"
    and name :: "'a \<Rightarrow> 'n"
    and samePrecept :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "name spouse = name goods"
    "\<forall> x y. name x = name y \<longrightarrow> samePrecept x y"
  shows "samePrecept spouse goods"
  using assms by blast

lemma two_different_objects_of_desire_can_fall_under_pauls_singular_name_for_coveting:
  fixes spouse goods :: "'a"
    and objectKind :: "'a \<Rightarrow> 'k"
    and genus :: "'a \<Rightarrow> 'g"
  assumes "genus spouse = genus goods"
    "objectKind spouse \<noteq> objectKind goods"
  shows "(genus spouse = genus goods \<and> spouse \<noteq> goods) \<and> \<not> (\<forall> a b. genus a = genus b \<longrightarrow> objectKind a = objectKind b)"
  using assms by metis

lemma augustines_three_and_seven_division_can_separate_the_two_desires_while_preserving_the_moral_extension_of_the_alternative_four_and_six:
  fixes person :: "'p"
    and otherGod imageCult covetsSpouse covetsGoods fourSix threeSeven :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. fourSix p \<longleftrightarrow> ((\<not> otherGod p \<and> \<not> imageCult p) \<and> \<not> (covetsSpouse p \<or> covetsGoods p))"
    "\<forall> p. threeSeven p \<longleftrightarrow> (\<not> (otherGod p \<or> imageCult p) \<and> (\<not> covetsSpouse p \<and> \<not> covetsGoods p))"
    "covetsGoods person"
  shows "(\<forall> p. fourSix p \<longleftrightarrow> threeSeven p) \<and> (\<not> fourSix person \<and> \<not> threeSeven person)"
proof -
  note lists = separating_the_image_clause_and_joining_the_two_desires_can_leave_unchanged_which_acts_the_commandments_exclude[where otherGod=otherGod and imageCult=imageCult and covetsSpouse=covetsSpouse and covetsGoods=covetsGoods and keepsFourSix=fourSix and keepsThreeSeven=threeSeven, OF assms(1,2)]
  from lists assms(3) show ?thesis by blast
qed

lemma the_sanctuary_image_named_differently_in_aquinas_and_exodus_still_supplies_a_counterexample_to_prohibiting_all_representation:
  fixes invented portrait image :: "'a"
    and seraphim cherubim :: "'n"
    and hasModel forWorship prohibited represented commanded :: "'a \<Rightarrow> bool"
    and usedLabel :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<not> hasModel invented"
    "hasModel portrait"
    "forWorship invented"
    "forWorship portrait"
    "\<forall> x. forWorship x \<longrightarrow> prohibited x"
    "commanded image"
    "represented image"
    "\<forall> x. commanded x \<longrightarrow> \<not> prohibited x"
    "usedLabel seraphim image"
    "usedLabel cherubim image"
    "seraphim \<noteq> cherubim"
  shows "(usedLabel seraphim image \<and> usedLabel cherubim image \<and> seraphim \<noteq> cherubim) \<and> (\<not> forWorship image \<and> \<not> (\<forall> x. represented x \<longrightarrow> prohibited x))"
proof -
  note scope = the_prohibition_on_setting_up_images_for_worship_does_not_forbid_every_representation_made_by_command[where invention=invented and portrait=portrait and sanctuaryImage=image and hasModel=hasModel and madeForWorship=forWorship and prohibited=prohibited and represented=represented and commanded=commanded, OF assms(1-8)]
  from scope assms(9-11) show ?thesis by blast
qed

end
