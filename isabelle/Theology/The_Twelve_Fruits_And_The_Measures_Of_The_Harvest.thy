theory The_Twelve_Fruits_And_The_Measures_Of_The_Harvest
  imports Moral_Fruits
begin

lemma one_sanctifying_end_can_be_common_to_distinct_kinds_of_operation:
  fixes kind :: "'a \<Rightarrow> 'k" and aim :: "'a \<Rightarrow> 'e" and virtue removesSin :: "'a \<Rightarrow> bool"
  assumes "virtue a \<and> virtue b" "kind a \<noteq> kind b" "\<forall> x. virtue x \<longrightarrow> removesSin x" "\<forall> x. virtue x \<longrightarrow> aim x = endGood"
  shows "(removesSin a \<and> removesSin b) \<and> aim a = aim b \<and> \<not> (\<forall> x y. aim x = aim y \<longrightarrow> kind x = kind y)"
  using assms by metis

lemma thirty_sixty_and_a_hundred_can_measure_three_grades_of_one_virtue:
  fixes kind :: "'a \<Rightarrow> 'k" and yieldOf :: "'a \<Rightarrow> nat"
  assumes "kind married = kind widowed \<and> kind widowed = kind virgin"
    "yieldOf married = 30 \<and> yieldOf widowed = 60 \<and> yieldOf virgin = 100"
  shows "(kind married = kind virgin \<and> yieldOf married < yieldOf widowed \<and> yieldOf widowed < yieldOf virgin) \<and>
    \<not> (\<forall> x y. kind x = kind y \<longrightarrow> yieldOf x = yieldOf y)"
  proof -
    have grades: "yieldOf married < yieldOf widowed \<and> yieldOf widowed < yieldOf virgin"
      using assms(2) by auto
    have unequal: "yieldOf married \<noteq> yieldOf widowed" using grades by auto
    show ?thesis using grades unequal assms(1) by metis
  qed

lemma charity_leads_to_joy_and_peace_requires_two_kinds_of_rest:
  fixes charity present joy externalRest desireRest perfect :: "'a \<Rightarrow> bool"
  assumes "charity h" "\<forall> x. charity x \<longrightarrow> present x" "\<forall> x. charity x \<longrightarrow> present x \<longrightarrow> joy x"
    "\<forall> x. perfect x \<longleftrightarrow> joy x \<and> externalRest x \<and> desireRest x"
  shows "joy h \<and> ((externalRest h \<and> desireRest h) \<longleftrightarrow> perfect h) \<and> (\<not> desireRest h \<longrightarrow> \<not> perfect h)"
  using assms by blast

lemma patience_in_adversity_and_long_suffering_in_delay_preserve_another_ground_of_delight:
  fixes threat delay grieving steady joyInSteadiness :: "'a \<Rightarrow> bool"
  assumes "threat p \<and> grieving p \<and> steady p" "delay q \<and> steady q" "\<forall> x. steady x \<longrightarrow> joyInSteadiness x"
  shows "(threat p \<and> joyInSteadiness p) \<and> (delay q \<and> joyInSteadiness q) \<and>
    \<not> (\<forall> x. grieving x \<longrightarrow> \<not> joyInSteadiness x)" using assms by blast

lemma intending_kindness_doing_it_and_refraining_from_fraud_are_separable:
  shows "\<exists> (wills :: bool \<Rightarrow> bool) (performs :: bool \<Rightarrow> bool) (angryInjury :: bool \<Rightarrow> bool) (fraud :: bool \<Rightarrow> bool).
    (\<forall> x. performs x \<longrightarrow> wills x) \<and> (wills False \<and> \<not> performs False) \<and>
    (\<not> angryInjury False \<and> fraud False) \<and> (performs True \<and> \<not> fraud True)"
  by (rule exI[where x="\<lambda>x. True"], rule exI[where x="\<lambda>x. x"], rule exI[where x="\<lambda>x. False"],
      rule exI[where x="\<lambda>x. \<not> x"], simp)

lemma the_two_senses_of_faith_have_distinct_objects_and_a_shared_place_among_the_fruits:
  fixes pledge submits neighbor upward fraud whole :: "'a \<Rightarrow> bool"
  assumes "pledge w" "submits b" "\<forall> x. pledge x \<longrightarrow> neighbor x" "\<forall> x. submits x \<longrightarrow> upward x"
    "\<forall> x. pledge x \<longrightarrow> \<not> fraud x" "\<forall> x. upward x \<longrightarrow> whole x"
  shows "(neighbor w \<and> \<not> fraud w) \<and> (upward b \<and> whole b)"
  using fidelity_and_faith_order_different_relations[where keepsPledge=pledge and submitsIntellect=submits
    and ordersNeighbor=neighbor and ordersToGod=upward and promise=w and belief=b] assms by blast

lemma resisting_desire_differs_from_its_absence_while_both_can_exclude_yielding:
  fixes desire yields :: "'a \<Rightarrow> bool"
  assumes "desire continent \<and> \<not> yields continent" "\<not> desire chaste \<and> \<not> yields chaste"
  shows "continent \<noteq> chaste \<and> (\<not> yields continent \<and> \<not> yields chaste) \<and> \<not> (\<forall> x. \<not> yields x \<longrightarrow> \<not> desire x)"
  using assms by blast

lemma faith_as_a_foundation_can_complete_assent_to_what_is_unseen:
  fixes first certain complete joy :: "'a \<Rightarrow> bool"
  assumes "first a \<and> certain a" "\<forall> x. certain x \<longrightarrow> complete x \<and> joy x"
  shows "(first a \<and> complete a \<and> joy a) \<and> \<not> (\<forall> x. first x \<longrightarrow> \<not> complete x)" using assms by blast

lemma coverage_by_a_named_mode_does_not_require_naming_each_act:
  fixes acts listed :: "'a \<Rightarrow> bool" and mode :: "'a \<Rightarrow> 'm"
  assumes "acts wisdom \<and> \<not> listed wisdom" "\<forall> x. acts x \<longrightarrow> (\<exists> y. listed y \<and> mode x = mode y)"
  shows "(\<exists> y. listed y \<and> wisdom \<noteq> y \<and> mode wisdom = mode y) \<and> \<not> (\<forall> x. acts x \<longrightarrow> listed x)"
  using assms by blast

datatype fruit_word = Caritas | Gaudium | Pax | Patientia | Benignitas | Bonitas | Longanimitas
  | Mansuetudo | Fides | Modestia | Continentia | Castitas

definition clementine_galatians :: "fruit_word list" where
  "clementine_galatians = [Caritas, Gaudium, Pax, Patientia, Benignitas, Bonitas, Longanimitas,
    Mansuetudo, Fides, Modestia, Continentia, Castitas]"

definition augustine_on_galatians :: "fruit_word list" where
  "augustine_on_galatians = [Caritas, Gaudium, Pax, Longanimitas, Benignitas, Bonitas,
    Fides, Mansuetudo, Continentia]"

lemma augustines_latin_list_and_the_clementine_list_differ_in_membership_and_order:
  shows "length clementine_galatians = 12 \<and> length augustine_on_galatians = 9 \<and>
    (Modestia \<in> set clementine_galatians \<and> Modestia \<notin> set augustine_on_galatians) \<and>
    (clementine_galatians ! 7 = Mansuetudo \<and> clementine_galatians ! 8 = Fides) \<and>
    (augustine_on_galatians ! 6 = Fides \<and> augustine_on_galatians ! 7 = Mansuetudo)"
  by (simp add: clementine_galatians_def augustine_on_galatians_def)

end
