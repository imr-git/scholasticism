theory Aquinas_TheWordAndTheOriginOfLove
  imports Aquinas_LivingOriginAndTheGenerationOfTheWord
begin

lemma a_repeated_successor_rule_is_the_premise_needed_to_turn_two_processions_into_an_unbounded_series:
  fixes attained :: "nat \<Rightarrow> bool"
    and ceiling :: "nat"
  assumes "attained 1"
    "\<forall> n. attained n \<longrightarrow> attained (n+1)"
    "\<forall> n. attained n \<longrightarrow> n \<le> ceiling"
  shows "False"
  proof -
  have h: "attained (n+1)" for n
  proof (induction n)
    case 0 then show ?case using assms(1) by simp
  next
    case (Suc n) then show ?case using assms(2)[THEN spec, of "n+1"] by simp
  qed
  have "ceiling+1 \<le> ceiling" using assms(3)[THEN spec, of "ceiling+1"] h[of ceiling] by blast
  then show False by simp
qed

lemma one_communicated_nature_determines_only_one_procession_if_the_nature_identifies_the_mode:
  fixes generation love :: "'person"
    and communicated :: "'person \<Rightarrow> 'kind"
    and divineNature :: "'kind"
  assumes "communicated generation = divineNature \<and> communicated love = divineNature"
    "\<forall> p q. communicated p = communicated q \<longrightarrow> p = q"
  shows "generation = love"
  using assms by metis

lemma identity_of_the_underlying_faculty_identifies_two_processions_only_if_the_faculty_alone_indexes_them:
  fixes intellect will word love :: "'kind"
    and modeFrom :: "'kind \<Rightarrow> 'kind"
  assumes "intellect = will"
    "modeFrom intellect = word \<and> modeFrom will = love"
  shows "word = love"
  using assms by auto

lemma the_other_paraclete_and_the_son_provide_distinct_termini_for_proceeding:
  fixes son spirit :: "'person"
    and word love :: "'kind"
    and terminus :: "'kind \<Rightarrow> 'person"
    and proceeds :: "'kind \<Rightarrow> bool"
  assumes "proceeds word \<and> proceeds love"
    "terminus word = son \<and> terminus love = spirit"
    "son \<noteq> spirit"
  shows "(\<exists> p q. proceeds p \<and> proceeds q \<and> p \<noteq> q) \<and> terminus word \<noteq> terminus love"
  proof -
  have w: "proceeds word" and l: "proceeds love" and a: "terminus word = son" and c: "terminus love = spirit" using assms(1,2) by auto
  have h: "proceeds word \<and> proceeds love \<and> word \<noteq> love" by (rule two_distinct_processions_from_distinct_termini[where son=son and spirit=spirit and verbal=word and loving=love and terminus=terminus and procession=proceeds, OF w l a c assms(3)])
  then show ?thesis using a c assms(3) by metis
qed

lemma an_object_can_be_present_as_conceived_and_as_loved_without_identifying_the_two_relations:
  fixes knower :: "'person"
    and object :: "'kind"
    and conceived loved :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p g. loved p g \<longrightarrow> conceived p g"
    "conceived knower object \<and> \<not> loved knower object"
  shows "(\<forall> p g. loved p g \<longrightarrow> conceived p g) \<and> \<not> (\<forall> p g. conceived p g \<longrightarrow> loved p g)"
  using assms by auto

lemma a_second_and_final_internal_mode_provides_a_finite_counterexample_to_the_regress_rule:
  fixes admitted :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. admitted n \<longleftrightarrow> n = 0 \<or> n = 1"
  shows "(admitted 0 \<and> admitted 1) \<and> \<not> (\<forall> n. admitted n \<longrightarrow> admitted (n+1))"
  proof -
  have z: "admitted 0" and s: "admitted 1" and n: "\<not> admitted 2" using assms by auto
  have no: "\<not> (\<forall> n. admitted n \<longrightarrow> admitted (n+1))" using s n by (metis one_add_one)
  show ?thesis using z s no by blast
qed

lemma two_personal_termini_can_receive_a_single_nature_so_that_the_nature_does_not_count_the_modes:
  fixes word love :: "'person"
    and divineNature :: "'kind"
    and gives :: "'person \<Rightarrow> 'kind"
    and immanent :: "'person \<Rightarrow> bool"
  assumes "immanent word \<and> immanent love"
    "\<forall> p. immanent p \<longrightarrow> gives p = divineNature"
    "word \<noteq> love"
  shows "gives word = gives love \<and> \<not> (\<forall> p q. gives p = gives q \<longrightarrow> p = q)"
  using assms by metis

lemma an_asymmetric_order_between_conceiving_and_loving_distinguishes_the_modes_without_requiring_distinct_substances:
  fixes word love :: "'kind"
    and substance :: "'kind \<Rightarrow> 'person"
    and presupposes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "presupposes love word"
    "\<forall> m. \<not> presupposes m m"
    "substance word = substance love"
  shows "word \<noteq> love \<and> substance word = substance love \<and> \<not> (\<forall> p q. substance p = substance q \<longrightarrow> p = q)"
  using assms by metis

end
