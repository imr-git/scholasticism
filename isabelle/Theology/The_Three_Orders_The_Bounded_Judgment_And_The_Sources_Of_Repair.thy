theory The_Three_Orders_The_Bounded_Judgment_And_The_Sources_Of_Repair
  imports Moral_Sin_Species
begin

lemma three_nested_orders_admit_exclusive_classes_by_the_respect_of_the_debt:
  fixes divine rational social :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. social a \<longrightarrow> rational a" "\<forall> a. rational a \<longrightarrow> divine a"
    "divine worship \<and> \<not> rational worship" "rational personal \<and> \<not> social personal" "social neighbor"
  shows "(\<forall> a. divine a \<longleftrightarrow> (divine a \<and> \<not> rational a) \<or> (rational a \<and> \<not> social a) \<or> social a) \<and>
    (\<forall> a. social a \<longrightarrow> \<not> (divine a \<and> \<not> rational a)) \<and> (\<exists> a. divine a \<and> \<not> rational a) \<and>
    (\<exists> a. rational a \<and> \<not> social a) \<and> (\<exists> a. social a)" using assms by blast

lemma a_bounded_scale_of_judgment_can_respect_order_without_identifying_all_degrees_of_fault:
  shows "\<exists> measure :: nat \<Rightarrow> nat. (\<forall> n. measure n \<le> 40) \<and>
    (\<forall> n m. n \<le> m \<longrightarrow> measure n \<le> measure m) \<and> measure 0 < measure 1 \<and>
    (\<exists> a b. a < b \<and> measure a = measure b)"
  apply (rule exI[where x="\<lambda>n. min n 40"])
  apply (intro conjI)
     apply simp
    apply (meson min.mono order_refl)
   apply (simp add: min_def)
  by (rule exI[where x=40], rule exI[where x=41], simp)

lemma a_consequent_mark_can_vary_within_one_species_while_distinguishing_two_other_species:
  fixes kind :: "'a \<Rightarrow> 'k" and mark :: "'a \<Rightarrow> bool"
  assumes "kind crow \<noteq> kind swan \<and> mark crow \<noteq> mark swan"
    "kind p = kind q \<and> mark p = mark crow \<and> mark q = mark swan"
  shows "(\<exists> a b. kind a \<noteq> kind b \<and> mark a \<noteq> mark b) \<and> (\<exists> a b. kind a = kind b \<and> mark a \<noteq> mark b) \<and>
    \<not> (\<forall> a b. mark a \<noteq> mark b \<longrightarrow> kind a \<noteq> kind b)" using assms by metis

lemma failure_of_repair_from_a_retained_end_does_not_exclude_a_new_principle_from_without:
  fixes retains internal turnsAway restored :: "'a \<Rightarrow> bool"
  assumes endPreserved: "retains lesser" and remedy: "\<forall> x. retains x \<longrightarrow> internal x"
    and aversion: "turnsAway grave" and loss: "\<forall> x. turnsAway x \<longrightarrow> \<not> retains x"
    and needsEnd: "\<forall> x. internal x \<longrightarrow> retains x" and gift: "restored grave"
  shows "internal lesser \<and> (\<not> internal grave \<and> restored grave) \<and> \<not> (\<forall> x. \<not> internal x \<longrightarrow> \<not> restored x)"
  using preserving_the_end_leaves_a_principle_of_repair[where retainsEnd=retains and reparableByPrinciple=internal
    and turnsAway=turnsAway and venial=lesser and mortal=grave] assms by blast

lemma equal_numbers_of_stages_can_mark_distinct_progressions_in_gregory:
  fixes inward outward :: "nat \<Rightarrow> 's" and hidden disclosed :: "'s \<Rightarrow> bool"
  assumes "\<forall> i<4. hidden (inward i)" "disclosed (outward 1)" "\<forall> s. hidden s \<longrightarrow> \<not> disclosed s"
  shows "inward 1 \<noteq> outward 1 \<and> \<not> (\<forall> i<4. inward i = outward i)"
  proof -
    have h: "hidden (inward 1)" using assms(1) by simp
    have apart: "inward 1 \<noteq> outward 1" using h assms(2,3) by metis
    have one: "(1::nat) < 4" by simp
    show ?thesis using apart one by blast
  qed

lemma an_origin_in_sense_can_be_common_to_faults_whose_pleasures_have_different_ends:
  fixes origin contact :: "'a \<Rightarrow> bool"
  assumes "origin eating \<and> origin praise" "contact eating \<and> \<not> contact praise"
  shows "(\<exists> a b. origin a \<and> origin b \<and> contact a \<and> \<not> contact b) \<and> \<not> (\<forall> a. origin a \<longrightarrow> contact a)"
  using assms by blast

lemma the_two_readings_of_wronging_ones_body_each_allow_another_kind_of_bodily_delight:
  fixes carnal absorbed injures :: "'a \<Rightarrow> bool"
  assumes "carnal caseOne" "carnal food" "absorbed caseOne \<and> \<not> absorbed food" "injures caseOne \<and> \<not> injures food"
  shows "\<forall> gloss. (gloss = absorbed \<or> gloss = injures) \<longrightarrow> (carnal caseOne \<and> gloss caseOne) \<and>
    (carnal food \<and> \<not> gloss food) \<and> \<not> (\<forall> a. carnal a \<longrightarrow> gloss a)"
  using assms by metis

end
