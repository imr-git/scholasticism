theory Aquinas_LoveAsAnActOfIntellectualAppetite
  imports Aquinas_TheFiveSignsAndTheirObjects
begin

lemma calling_all_love_a_passion_would_exclude_love_from_an_impassible_agent:
  fixes god :: "'kind"
    and loves undergoesPassion :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. loves x \<longrightarrow> undergoesPassion x"
    "\<not> undergoesPassion god"
  shows "\<not> loves god"
  using assms by auto

lemma a_common_classification_of_love_anger_and_sorrow_does_not_on_its_own_transfer_figurative_predication:
  fixes love anger :: "'kind"
    and affection figurative :: "'kind \<Rightarrow> bool"
  assumes "affection love \<and> affection anger"
    "figurative anger"
    "\<forall> x y. affection x \<longrightarrow> affection y \<longrightarrow> figurative y \<longrightarrow> figurative x"
  shows "figurative love"
  using assms by auto

lemma dionysiuss_unifying_power_would_require_composition_only_if_every_union_joined_really_distinct_parts:
  fixes god :: "'kind"
    and loves unites composite :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. loves x \<longrightarrow> unites x"
    "\<forall> x. unites x \<longrightarrow> composite x"
    "\<not> composite god"
  shows "\<not> loves god"
  using assms by auto

lemma the_first_letter_of_john_attributes_love_to_god_as_its_source:
  fixes god community :: "'kind"
    and sendsSonForLife willsLifeFor loves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sendsSonForLife god community"
    "\<forall> x y. sendsSonForLife x y \<longrightarrow> willsLifeFor x y"
    "\<forall> x y. willsLifeFor x y \<longrightarrow> loves x y"
  shows "loves god community \<and> (\<exists> y. willsLifeFor god y)"
  using assms by auto

lemma a_present_good_enjoyed_or_an_absent_good_desired_has_already_been_taken_as_lovable:
  fixes desired enjoyed loved :: "'kind \<Rightarrow> bool"
  assumes "\<exists> x. desired x \<or> enjoyed x"
    "\<forall> x. desired x \<longrightarrow> loved x"
    "\<forall> x. enjoyed x \<longrightarrow> loved x"
  shows "\<exists> x. loved x"
  using desire_and_joy_presuppose_love[where desired=desired and enjoyed=enjoyed and loved=loved, OF assms] .

lemma hatred_of_what_opposes_a_loved_good_and_sorrow_at_its_loss_presuppose_some_love:
  fixes hated sorrowful loved :: "'kind \<Rightarrow> bool"
    and opposes lossOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. hated x \<longrightarrow> (\<exists> y. loved y \<and> opposes x y)"
    "\<forall> x. sorrowful x \<longrightarrow> (\<exists> y. loved y \<and> lossOf x y)"
    "\<exists> x. hated x \<or> sorrowful x"
  shows "\<exists> y. loved y"
  using assms by auto

lemma love_in_sense_appetite_can_be_a_bodily_passion_without_all_intellectual_love_requiring_a_bodily_change:
  fixes sensory intellectual :: "'kind"
    and actOfLove bodilyChange passion :: "'kind \<Rightarrow> bool"
  assumes "actOfLove sensory \<and> bodilyChange sensory"
    "actOfLove intellectual \<and> \<not> bodilyChange intellectual"
    "\<forall> x. passion x \<longrightarrow> bodilyChange x"
  shows "\<not> passion intellectual \<and> \<not> (\<forall> x. actOfLove x \<longrightarrow> passion x)"
  using assms by auto

lemma an_attendant_bodily_change_and_a_defect_in_the_formal_account_of_an_affection_are_different_conditions:
  fixes desire grief love joy :: "'kind"
    and lacksGood presentEvil formallyDeficient :: "'kind \<Rightarrow> bool"
  assumes "lacksGood desire \<and> presentEvil grief"
    "(\<forall> x. lacksGood x \<longrightarrow> formallyDeficient x) \<and> (\<forall> x. presentEvil x \<longrightarrow> formallyDeficient x)"
    "\<not> formallyDeficient love \<and> \<not> formallyDeficient joy"
  shows "formallyDeficient desire \<and> formallyDeficient grief \<and> \<not> formallyDeficient love \<and> \<not> formallyDeficient joy"
  using assms by auto

lemma willing_good_for_another_establishes_a_relation_to_the_beloved_without_adding_a_component_to_the_lover:
  fixes god ownGood creature gift :: "'kind"
    and willsFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and partOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "willsFor ownGood god \<and> ownGood = god"
    "willsFor gift creature"
    "creature \<noteq> god"
    "\<forall> x. partOf x god \<longrightarrow> x = god"
  shows "willsFor god god \<and> willsFor gift creature \<and> \<not> partOf creature god"
  using assms by auto

end
