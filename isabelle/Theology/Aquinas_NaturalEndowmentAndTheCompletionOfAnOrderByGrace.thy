theory Aquinas_NaturalEndowmentAndTheCompletionOfAnOrderByGrace
  imports Aquinas_IndividualOfficesWithinACommonRank
begin

lemma requiring_grace_for_a_holy_order_only_excludes_nature_if_the_two_grounds_cannot_cooperate:
  fixes recipient :: "'spirit"
    and holy graced disposed :: "'spirit \<Rightarrow> bool"
  assumes "\<forall> x. holy x \<longrightarrow> graced x"
    "holy recipient \<and> disposed recipient"
  shows "(graced recipient \<and> disposed recipient) \<and> \<not> (\<forall> x. holy x \<longrightarrow> \<not> disposed x)"
  using assms by blast

lemma the_pauline_gift_of_charity_applies_to_the_seraph_on_the_added_premise_about_the_good_angels_will:
  fixes human seraph :: "'creature"
    and saint angel burning upright received :: "'creature \<Rightarrow> bool"
  assumes "saint human"
    "\<forall> p. saint p \<longrightarrow> received p"
    "angel seraph \<and> burning seraph"
    "\<forall> a. burning a \<longrightarrow> upright a"
    "\<forall> a. angel a \<longrightarrow> upright a \<longrightarrow> received a"
  shows "(received human \<and> received seraph) \<and> (angel seraph \<and> upright seraph)"
  using assms by blast

lemma two_humans_of_the_same_nature_assigned_different_offices_rule_out_determining_those_offices_by_species_alone:
  fixes bishop deacon :: "'minister"
    and nature :: "'minister \<Rightarrow> 'species"
    and office :: "'minister \<Rightarrow> 'office"
  assumes "nature bishop = nature deacon"
    "office bishop \<noteq> office deacon"
  shows "bishop \<noteq> deacon \<and> \<not> (\<exists> f. \<forall> p. office p = f (nature p))"
  using assms by metis

lemma two_forms_of_the_masters_definition_agree_on_natural_endowment_and_grace_where_the_grounds_of_sharing_are_made_explicit:
  fixes first second :: "'spirit"
    and sharesGift participates sameGrace sameOrder :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes "\<forall> a b. sameOrder a b \<longleftrightarrow> sameGrace a b \<and> sharesGift a b"
    "\<forall> a b. sharesGift a b \<longleftrightarrow> participates a b"
    "sameOrder first second"
  shows "(sameGrace first second \<and> participates first second) \<and> (\<forall> a b. sameOrder a b \<longleftrightarrow> sameGrace a b \<and> participates a b)"
  using assms by blast

lemma the_masters_definition_and_his_later_question_about_the_first_instant_can_be_distinguished_without_assigning_the_summa_a_date_for_grace:
  fixes higher lower :: "'spirit"
    and initial :: "'stage"
    and subtlety discernment :: "'spirit \<Rightarrow> nat"
    and suited commonGift established :: "'stage \<Rightarrow> bool"
  assumes "subtlety lower < subtlety higher"
    "discernment lower < discernment higher"
    "suited initial"
    "\<not> commonGift initial"
    "\<forall> t. established t \<longrightarrow> commonGift t"
  shows "(suited initial \<and> \<not> established initial) \<and> higher \<noteq> lower \<and> \<not> (discernment higher \<le> discernment lower)"
  using both_natural_comparisons_in_the_fuller_text_can_precede_the_gracious_constitution_of_an_order[where higher=higher and lower=lower and initial=initial and subtlety=subtlety and discernment=discernment and suited=suited and commonGift=commonGift and orderEstablished=established, OF assms] assms(3) by blast

lemma natural_knowledge_and_love_can_be_assigned_without_the_further_gift_required_for_vision_and_unshakable_fruition:
  fixes first second :: "'case"
    and natural gifted fruition :: "'case \<Rightarrow> bool"
  assumes "natural first \<and> natural second"
    "\<not> gifted first \<and> gifted second"
    "\<forall> x. natural x \<longrightarrow> gifted x \<longrightarrow> fruition x"
    "\<forall> x. fruition x \<longrightarrow> gifted x"
  shows "(natural first \<and> \<not> fruition first) \<and> (natural second \<and> fruition second) \<and> first \<noteq> second"
  using natural_capacity_and_grace_enter_angelic_order_differently[where angel=second and disposedByNature=natural and receivesGrace=gifted and obtainsVision=fruition, OF assms(1)[THEN conjunct2] assms(2)[THEN conjunct2] assms(3)] assms by metis

lemma the_degree_of_natural_capacity_can_order_the_actual_bestowal_of_grace_without_itself_becoming_the_final_gift:
  fixes higher lower :: "'person"
    and capacity turns grace glory rank :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "capacity higher lower"
    "\<forall> a b. capacity a b \<longrightarrow> turns a b"
    "\<forall> a b. turns a b \<longrightarrow> grace a b"
    "\<forall> a b. turns a b \<longrightarrow> glory a b"
    "\<forall> a b. glory a b \<longrightarrow> rank a b"
  shows "(capacity higher lower \<and> grace higher lower) \<and> (glory higher lower \<and> rank higher lower)"
  using unimpeded_full_use_of_unequal_capacity_propagates_a_strict_comparison_through_conversion_to_grace_and_glory[where lower=lower and higher=higher and capacity=capacity and converts=turns and moreGrace=grace and moreGlory=glory, OF assms(1-4)] assms(1,5) by blast

lemma the_common_need_for_grace_in_holy_office_leaves_open_a_difference_between_angelic_and_human_ranking:
  fixes humanOne humanTwo high low :: "'subject"
    and natural degree :: "'subject \<Rightarrow> nat"
    and holy loves received :: "'subject \<Rightarrow> bool"
  assumes "holy high \<and> loves low"
    "\<forall> x. holy x \<or> loves x \<longrightarrow> received x"
    "natural low < natural high \<and> degree low < degree high"
    "natural humanOne = natural humanTwo \<and> degree humanOne \<noteq> degree humanTwo"
  shows "(received high \<and> received low) \<and> (natural low < natural high \<and> degree low < degree high) \<and> \<not> (\<forall> x y. natural x = natural y \<longrightarrow> degree x = degree y)"
  using assms by blast

end
