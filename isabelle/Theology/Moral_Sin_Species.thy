theory Moral_Sin_Species
  imports Moral_Vice
begin

lemma the_chosen_object_distinguishes_sins_in_species:
  fixes objectOf :: "'a \<Rightarrow> 'o"
    and species :: "'a \<Rightarrow> 's"
    and x y :: "'a"
  assumes "objectOf x \<noteq> objectOf y"
    "\<forall> a b. species a = species b \<longrightarrow> objectOf a = objectOf b"
  shows "species x \<noteq> species y"
  using assms by blast

lemma bodily_delight_classifies_gluttony:
  fixes foodDelight bodilyCompletion carnal :: "'a \<Rightarrow> bool"
    and gluttony :: "'a"
  assumes "foodDelight gluttony"
    "\<forall> a. foodDelight a \<longrightarrow> bodilyCompletion a"
    "\<forall> a. bodilyCompletion a \<longrightarrow> carnal a"
  shows "carnal gluttony"
  using assms by blast

lemma one_efficient_motive_can_issue_in_different_kinds:
  fixes motive :: "'a \<Rightarrow> 'c"
    and species :: "'a \<Rightarrow> 's"
    and x y :: "'a"
  assumes "motive x = motive y"
    "species x \<noteq> species y"
  shows "\<not> (\<forall> a b. motive a = motive b \<longrightarrow> species a = species b)"
  using assms by blast

lemma different_debts_distinguish_disordered_objects:
  fixes orderViolated :: "'a \<Rightarrow> 'd"
    and objectKind :: "'a \<Rightarrow> 's"
    and unbelief injustice :: "'a"
  assumes "orderViolated unbelief \<noteq> orderViolated injustice"
    "\<forall> a b. objectKind a = objectKind b \<longrightarrow> orderViolated a = orderViolated b"
  shows "objectKind unbelief \<noteq> objectKind injustice"
  using assms by blast

lemma preserving_the_end_leaves_a_principle_of_repair:
  fixes retainsEnd reparableByPrinciple turnsAway :: "'a \<Rightarrow> bool"
    and venial mortal :: "'a"
  assumes "retainsEnd venial"
    "\<forall> x. retainsEnd x \<longrightarrow> reparableByPrinciple x"
    "turnsAway mortal"
    "\<forall> x. turnsAway x \<longrightarrow> \<not> retainsEnd x"
  shows "reparableByPrinciple venial \<and> \<not> retainsEnd mortal"
  using assms by blast

lemma commission_and_omission_can_share_an_end:
  fixes performs :: "'a \<Rightarrow> bool"
    and endOf :: "'a \<Rightarrow> 'g"
    and taking withholding :: "'a"
  assumes "performs taking"
    "\<not> performs withholding"
    "endOf taking = endOf withholding"
  shows "taking \<noteq> withholding \<and> endOf taking = endOf withholding"
  using assms by metis

lemma one_intended_end_can_order_thought_speech_and_deed:
  fixes intended :: "'a \<Rightarrow> 'o"
    and kind :: "'o \<Rightarrow> 's"
    and thought speech deed :: "'a"
  assumes "intended thought = intended speech"
    "intended speech = intended deed"
  shows "kind (intended thought) = kind (intended deed)"
  using assms by metis

lemma excess_and_deficiency_can_have_contrary_objects:
  fixes motive :: "'a \<Rightarrow> 'm"
    and opposed :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and excess defect :: "'a"
  assumes "opposed (motive excess) (motive defect)"
    "\<forall> x. \<not> opposed x x"
  shows "motive excess \<noteq> motive defect"
  using assms by metis

lemma a_circumstance_can_supply_a_new_motive:
  fixes motive :: "'a \<Rightarrow> 'm"
    and species :: "'a \<Rightarrow> 's"
    and early delicate :: "'a"
  assumes "motive early \<noteq> motive delicate"
    "\<forall> x y. species x = species y \<longrightarrow> motive x = motive y"
  shows "species early \<noteq> species delicate"
  using assms by blast

end
