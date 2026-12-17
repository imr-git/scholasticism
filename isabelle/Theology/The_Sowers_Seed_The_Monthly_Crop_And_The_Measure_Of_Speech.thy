theory The_Sowers_Seed_The_Monthly_Crop_And_The_Measure_Of_Speech
  imports The_Twelve_Fruits_And_The_Measures_Of_The_Harvest
begin

lemma the_image_of_a_seed_does_not_identify_every_human_act_with_its_divine_principle:
  fixes born seed :: "'p \<Rightarrow> bool" and acts inspired :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "born person" "\<forall> p. born p \<longrightarrow> seed p" "acts person work \<and> \<not> inspired person work"
  shows "seed person \<and> \<not> (\<forall> p a. seed p \<longrightarrow> acts p a \<longrightarrow> inspired p a)" using assms by blast

lemma a_species_present_under_only_one_account_distinguishes_the_classes:
  fixes species :: "'a \<Rightarrow> 'k" and fruit blessed :: "'a \<Rightarrow> bool"
  assumes "\<exists> a. fruit a \<and> species a = k" "\<forall> a. blessed a \<longrightarrow> species a \<noteq> k"
  shows "(\<exists> a. fruit a \<and> \<not> blessed a) \<and> \<not> (\<forall> a. fruit a \<longleftrightarrow> blessed a)" using assms by blast

lemma a_monthly_harvest_does_not_determine_which_crop_corresponds_to_charity:
  shows "\<exists> (first :: nat \<Rightarrow> nat) (second :: nat \<Rightarrow> nat).
    bij_betw first {0..<12} {0..<12} \<and> bij_betw second {0..<12} {0..<12} \<and> first 0 = 0 \<and> second 0 = 1"
  proof -
    let ?s = "\<lambda>n :: nat. if n = 0 then 1 else if n = 1 then 0 else n"
    have inv: "\<And>n. ?s (?s n) = n" by auto
    have inj: "inj_on ?s {0..<12}" by (rule inj_onI, metis inv)
    have onto: "?s  ` {0..<12} = {0..<12}"
    proof
      show "?s ` {0..<12} \<subseteq> {0..<12}" by auto
      show "{0..<12} \<subseteq> ?s ` {0..<12}" using inv by (auto intro!: image_eqI[where x="?s _"])
    qed
    show ?thesis
      apply (rule exI[where x=id], rule exI[where x="?s"])
      using inj onto by (simp add: bij_betw_def)
  qed

lemma refraining_from_lawful_goods_goes_beyond_refusing_unlawful_use:
  fixes lawful takesChaste takesContinent :: "'a \<Rightarrow> bool"
  assumes "lawful good" "takesChaste good \<and> \<not> takesContinent good"
    "\<forall> x. \<not> lawful x \<longrightarrow> \<not> takesChaste x \<and> \<not> takesContinent x"
  shows "(\<exists> x. lawful x \<and> takesChaste x \<and> \<not> takesContinent x) \<and> (\<forall> x. takesContinent x \<longrightarrow> lawful x)"
  using assms by blast

lemma keeping_measure_in_words_and_deeds_requires_each_side_of_modesty:
  fixes said performed measured :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. said x \<longrightarrow> measured x" "performed a \<and> \<not> measured a"
  shows "(\<forall> x. said x \<longrightarrow> measured x) \<and> \<not> (\<forall> x. said x \<or> performed x \<longrightarrow> measured x)" using assms by blast

end
