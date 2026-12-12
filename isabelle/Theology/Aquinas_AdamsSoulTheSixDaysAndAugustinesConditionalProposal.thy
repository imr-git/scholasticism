theory Aquinas_AdamsSoulTheSixDaysAndAugustinesConditionalProposal
  imports Aquinas_TheRipenessOfFruitAndTheLimitsOfAngelicMinistry
begin

lemma the_order_of_creation_and_adornment_dates_the_soul_earlier_only_if_every_instance_of_creation_is_assigned_to_the_first_stage:
  fixes soul body :: "'thing"
    and time :: "'thing \<Rightarrow> nat"
    and first last :: "nat"
    and created :: "'thing \<Rightarrow> bool"
  assumes "first < last"
    "time body = last"
    "created soul"
  shows "(time soul = first \<longrightarrow> time soul < time body) \<and> (time soul = time body \<longrightarrow> \<not> (\<forall> x. created x \<longrightarrow> time x = first))"
  using assms by (metis less_irrefl)

lemma intellectual_likeness_to_an_angel_does_not_settle_whether_the_souls_production_belongs_to_the_date_of_the_angels:
  fixes soul angel livingBody :: "'thing"
    and date :: "'thing \<Rightarrow> nat"
    and likeIntellect likeLiving :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "likeIntellect soul angel"
    "likeLiving soul livingBody"
    "date angel \<noteq> date livingBody"
  shows "\<not> ((\<forall> x y. likeIntellect x y \<longrightarrow> date x = date y) \<and> (\<forall> x y. likeLiving x y \<longrightarrow> date x = date y))"
  using assms by metis

lemma a_soul_and_body_can_begin_together_although_the_soul_outlasts_the_body:
  fixes soul body :: "'thing"
    and starts lastsThrough :: "'thing \<Rightarrow> nat"
  assumes "starts soul = starts body"
    "lastsThrough body < lastsThrough soul"
  shows "\<not> starts soul < starts body \<and> \<not> (\<forall> x y. lastsThrough y < lastsThrough x \<longrightarrow> starts x < starts y)"
  using assms by (metis less_irrefl)

lemma the_first_actuality_of_this_organic_body_requires_an_appropriate_subject_if_the_soul_is_introduced_as_its_form:
  fixes beginning :: "'stage"
    and living :: "'body"
    and introducedAsForm present :: "'stage \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "introducedAsForm beginning living"
    "\<forall> t b. introducedAsForm t b \<longrightarrow> present t b"
  shows "present beginning living \<and> \<not> (\<forall> b. \<not> present beginning b)"
  using assms by blast

lemma a_merit_based_distribution_of_later_offices_and_an_exegetical_order_of_creation_supply_independent_reasons_for_the_two_prior_creation_proposals:
  fixes origen augustine :: "'reading"
    and earlier appealsToDesert appealsToGenesis :: "'reading \<Rightarrow> bool"
  assumes "earlier origen \<and> earlier augustine"
    "appealsToDesert origen \<and> \<not> appealsToDesert augustine"
    "appealsToGenesis augustine"
  shows "(earlier origen \<and> earlier augustine) \<and> (appealsToGenesis augustine \<and> origen \<noteq> augustine) \<and> \<not> (\<forall> r. earlier r \<longrightarrow> appealsToDesert r)"
  using assms by blast

lemma agreement_on_the_creation_of_later_souls_does_not_convert_augustines_reserved_conjecture_about_adam_into_a_universal_assertion:
  fixes prior atUnion :: "'reading"
    and adam :: "'soul"
    and later :: "'soul \<Rightarrow> bool"
    and inBody :: "'reading \<Rightarrow> 'soul \<Rightarrow> bool"
    and considered firmlyAsserted :: "'reading \<Rightarrow> bool"
  assumes "\<forall> s. later s \<longrightarrow> inBody prior s \<and> inBody atUnion s"
    "\<not> inBody prior adam"
    "inBody atUnion adam"
    "considered prior"
    "\<not> firmlyAsserted prior"
  shows "(\<forall> s. later s \<longrightarrow> (inBody prior s \<longleftrightarrow> inBody atUnion s)) \<and> prior \<noteq> atUnion \<and> \<not> (\<forall> r. considered r \<longrightarrow> firmlyAsserted r)"
  proof -
  note priorCase = the_prior_creation_of_adams_soul_is_a_conditional_reading_even_where_the_rule_for_other_souls_is_settled[where prior=prior and within=atUnion and adam=adam and later=later and inBody=inBody and considered=considered and firmlyAsserted=firmlyAsserted, OF assms]
  show ?thesis using priorCase assms(2,3) by blast
qed

lemma a_part_that_is_naturally_perfected_in_union_cannot_be_instituted_alone_under_the_rule_of_original_integrity:
  fixes soul :: "'thing"
    and initiallyPerfect naturallyEmbodied madeApart part :: "'thing \<Rightarrow> bool"
  assumes "initiallyPerfect soul"
    "part soul"
    "\<forall> x. part x \<longrightarrow> naturallyEmbodied x"
    "\<forall> x. naturallyEmbodied x \<longrightarrow> madeApart x \<longrightarrow> \<not> initiallyPerfect x"
  shows "(part soul \<and> \<not> madeApart soul) \<and> \<not> (\<forall> x. part x \<longrightarrow> madeApart x)"
  proof -
  have natural: "naturallyEmbodied soul" using assms(2,3) by blast
  note no = initial_integrity_excludes_the_souls_creation_in_isolation[where soul=soul and initiallyPerfect=initiallyPerfect and naturallyEmbodied=naturallyEmbodied and madeApart=madeApart, OF assms(1) natural assms(4)]
  show ?thesis using no assms(2) by blast
qed

lemma the_prior_institution_of_an_intellectual_kind_through_the_angels_does_not_require_the_prior_existence_of_adams_individual_soul:
  fixes causal chronological :: "'reading"
    and soul body angel :: "'thing"
    and date :: "'reading \<Rightarrow> 'thing \<Rightarrow> nat"
    and intellectual :: "'thing \<Rightarrow> bool"
  assumes "date causal angel < date causal soul"
    "intellectual soul \<and> intellectual angel"
    "date causal soul = date causal body \<and> date chronological soul = date chronological body"
    "date causal soul \<noteq> date chronological soul"
  shows "(intellectual angel \<and> date causal angel < date causal body) \<and> (date causal soul = date causal body \<and> date chronological soul = date chronological body) \<and> causal \<noteq> chronological"
  using assms by metis

lemma a_souls_being_created_without_matter_and_its_being_created_as_an_independent_species_are_distinct_conditions:
  fixes soul :: "'thing"
    and created form completeApart :: "'thing \<Rightarrow> bool"
  assumes "created soul"
    "form soul"
    "\<forall> x. form x \<longrightarrow> \<not> completeApart x"
  shows "(created soul \<and> \<not> completeApart soul) \<and> \<not> (\<forall> x. created x \<longrightarrow> completeApart x)"
  using assms by blast

lemma shared_intellectual_nature_and_being_the_formal_principle_of_an_animal_classify_the_soul_under_different_aspects:
  fixes soul angel :: "'thing"
    and intellectual animalForm institutionApart :: "'thing \<Rightarrow> bool"
  assumes "intellectual soul \<and> intellectual angel"
    "animalForm soul"
    "institutionApart angel"
    "\<forall> x. animalForm x \<longrightarrow> \<not> institutionApart x"
  shows "(intellectual soul \<and> \<not> institutionApart soul) \<and> (intellectual angel \<and> institutionApart angel) \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> institutionApart x)"
  using assms by blast

lemma the_defect_of_death_explains_later_separation_without_supplying_a_reason_for_separate_creation:
  fixes beginning endStage :: "'stage"
    and defective apart :: "'stage \<Rightarrow> bool"
  assumes "\<not> defective beginning"
    "defective endStage"
    "defective endStage \<longrightarrow> apart endStage"
    "apart beginning \<longrightarrow> defective beginning"
  shows "(apart endStage \<and> \<not> apart beginning) \<and> beginning \<noteq> endStage \<and> \<not> (\<forall> x y. apart x \<longrightarrow> apart y)"
  using assms by blast

end
