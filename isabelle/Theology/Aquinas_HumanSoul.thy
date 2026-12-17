theory Aquinas_HumanSoul
  imports Aquinas_SixDays
begin

lemma a_body_is_not_the_first_principle_of_life_as_body:
  fixes soul stone :: "'e"
    and corporeal lives firstPrinciple :: "'e \<Rightarrow> bool"
  assumes "firstPrinciple soul"
      "corporeal stone"
      "\<not> lives stone"
      "(\<forall> x. firstPrinciple x \<longrightarrow> corporeal x \<longrightarrow> (\<forall> y. corporeal y \<longrightarrow> lives y))"
  shows "\<not> corporeal soul"
  using assms by blast

lemma unrestricted_intellection_and_subsistence:
  fixes soul :: "'e"
    and bodily organBound operatesApart subsists :: "'e \<Rightarrow> bool"
    and knows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> f. knows soul f)"
      "(\<forall> x. bodily x \<or> organBound x \<longrightarrow> (\<exists> f. \<not> knows x f))"
      "(\<forall> x. \<not> organBound x \<longrightarrow> operatesApart x)"
      "(\<forall> x. operatesApart x \<longrightarrow> subsists x)"
  shows "\<not> bodily soul \<and> subsists soul"
  using assms by blast

lemma the_brute_soul_lacks_an_independent_operation:
  fixes soul :: "'e"
    and subsists :: "'e \<Rightarrow> bool"
    and performs requiresOrgan :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. subsists x \<longrightarrow> (\<exists> f. performs x f \<and> \<not> requiresOrgan x f))"
      "(\<forall> f. performs soul f \<longrightarrow> requiresOrgan soul f)"
  shows "\<not> subsists soul"
  using assms by blast

lemma the_subject_of_sensation_is_more_than_the_soul_alone:
  fixes person soul :: "'e"
    and sight :: "'f"
    and carries :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "carries person sight"
      "\<not> carries soul sight"
  shows "person \<noteq> soul"
  using assms by metis

lemma universal_reception_excludes_material_composition:
  fixes intellect :: "'e"
    and stoneForm :: "'f"
    and composed :: "'e \<Rightarrow> bool"
    and received individuated universalMode :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "received intellect stoneForm"
      "universalMode intellect stoneForm"
      "(\<forall> x f. composed x \<longrightarrow> received x f \<longrightarrow> individuated x f)"
      "(\<forall> x f. individuated x f \<longrightarrow> \<not> universalMode x f)"
  shows "\<not> composed intellect"
  using assms by blast

lemma two_modes_of_corruption_are_excluded_for_a_subsistent_form:
  fixes soul :: "'e"
    and perSe perAccidens corruptible subsists pureForm losesForm :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. corruptible x \<longrightarrow> perSe x \<or> perAccidens x)"
      "subsists soul"
      "(\<forall> x. subsists x \<longrightarrow> \<not> perAccidens x)"
      "pureForm soul"
      "(\<forall> x. perSe x \<longrightarrow> losesForm x)"
      "(\<forall> x. pureForm x \<longrightarrow> \<not> losesForm x)"
  shows "\<not> corruptible soul"
  using assms by blast

lemma essential_orientation_to_a_body_distinguishes_soul_from_angel:
  fixes soul angel :: "'e"
    and sameSpecies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and fitsBody :: "'e \<Rightarrow> bool"
  assumes "fitsBody soul"
      "\<not> fitsBody angel"
      "(\<forall> x y. sameSpecies x y \<longrightarrow> (fitsBody x \<longleftrightarrow> fitsBody y))"
  shows "\<not> sameSpecies soul angel"
  using assms by blast

lemma the_principle_by_which_this_person_understands_is_form:
  fixes person intellect :: "'e"
    and thinking :: "'f"
    and acts :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and firstBy :: "'e \<Rightarrow> 'f \<Rightarrow> 'e"
    and informs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "acts person thinking"
      "firstBy person thinking = intellect"
      "(\<forall> x f. acts x f \<longrightarrow> informs (firstBy x f) x)"
  shows "informs intellect person"
  using assms by metis

lemma distinct_acts_of_thinking_exclude_one_intellect_for_all:
  fixes plato socrates :: "'e"
    and intellectOf :: "'e \<Rightarrow> 'f"
    and actOf :: "'e \<Rightarrow> 'g"
    and principalOperation :: "'f \<Rightarrow> 'g"
  assumes "actOf plato \<noteq> actOf socrates"
      "(\<forall> x. actOf x = principalOperation (intellectOf x))"
  shows "intellectOf plato \<noteq> intellectOf socrates"
  using assms by metis

lemma one_intellective_soul_suffices_for_lower_vital_powers:
  fixes intellective sensitive nutritive :: "'e"
    and exercises :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and includesPower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "includesPower intellective sensitive"
      "includesPower sensitive nutritive"
      "(\<forall> x y f. includesPower x y \<longrightarrow> exercises y f \<longrightarrow> exercises x f)"
  shows "((\<forall> f. exercises sensitive f \<longrightarrow> exercises intellective f)) \<and> ((\<forall> f. exercises nutritive f \<longrightarrow> exercises intellective f))"
  using assms by blast

lemma a_prior_substantial_form_would_make_the_soul_accidental:
  fixes soul :: "'e"
    and priorForm actualBefore givesUnqualifiedBeing substantial :: "'e \<Rightarrow> bool"
  assumes "substantial soul"
      "(\<forall> f. substantial f \<longrightarrow> givesUnqualifiedBeing f)"
      "(\<forall> f. priorForm f \<longrightarrow> actualBefore f)"
      "(\<forall> f. actualBefore f \<longrightarrow> \<not> givesUnqualifiedBeing f)"
  shows "\<not> priorForm soul"
  using assms by blast

lemma the_human_body_is_fitted_to_knowledge_through_sense:
  fixes humanBody :: "'e"
    and learnsFromSense requiresTouch needsMean :: "'e \<Rightarrow> bool"
  assumes "learnsFromSense humanBody"
      "(\<forall> x. learnsFromSense x \<longrightarrow> requiresTouch x)"
      "(\<forall> x. requiresTouch x \<longrightarrow> needsMean x)"
  shows "needsMean humanBody"
  using assms by blast

lemma an_accident_cannot_mediate_the_first_substantial_actuality:
  fixes matter :: "'e"
    and interposed alreadyActual awaitsFirst :: "'e \<Rightarrow> bool"
  assumes "awaitsFirst matter"
      "(\<forall> x. interposed x \<longrightarrow> alreadyActual x)"
      "(\<forall> x. awaitsFirst x \<longrightarrow> \<not> alreadyActual x)"
  shows "\<not> interposed matter"
  using assms by blast

lemma formal_union_requires_no_intermediate_body:
  fixes soul body :: "'e"
    and informs mediated :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and intermediate :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "informs soul body"
      "(\<forall> x y. mediated x y \<longrightarrow> (\<exists> z. intermediate z x y))"
      "(\<forall> x y z. informs x y \<longrightarrow> \<not> intermediate z x y)"
  shows "\<not> mediated soul body"
  using assms by blast

lemma whole_essence_in_a_part_does_not_require_every_power:
  fixes eye ear :: "'e"
    and vision :: "'f"
    and livingPart essencePresent :: "'e \<Rightarrow> bool"
    and organFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "livingPart eye \<and> livingPart ear"
      "(\<forall> p. livingPart p \<longrightarrow> essencePresent p)"
      "organFor eye vision"
      "\<not> organFor ear vision"
  shows "essencePresent eye \<and> essencePresent ear \<and> organFor eye vision \<and> \<not> ((\<forall> p. livingPart p \<longrightarrow> organFor p vision))"
  using assms by blast

end
