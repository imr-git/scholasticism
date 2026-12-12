theory Aquinas_Creation
  imports Aquinas_Missions
begin

lemma participated_existence_has_a_first_source:
  fixes god :: "'e"
    and subsistent participated :: "'e \<Rightarrow> bool"
    and derives :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. subsistent x \<longrightarrow> x = god)"
      "(\<forall> x. subsistent x \<or> participated x)"
      "(\<forall> x. participated x \<longrightarrow> derives x god)"
  shows "(\<forall> x. x \<noteq> god \<longrightarrow> derives x god)"
  using assms by blast

lemma prime_matter_depends_on_the_cause_of_being:
  fixes thing :: "'e"
    and primeMatter :: "'f"
    and constitutes :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and contributesToBeing fromFirstCause :: "'f \<Rightarrow> bool"
  assumes "constitutes primeMatter thing"
      "(\<forall> f x. constitutes f x \<longrightarrow> contributesToBeing f)"
      "(\<forall> f. contributesToBeing f \<longrightarrow> fromFirstCause f)"
  shows "fromFirstCause primeMatter"
  using assms by blast

lemma determinate_forms_have_intelligible_exemplars:
  fixes creature :: "'e \<Rightarrow> bool"
    and formOf :: "'e \<Rightarrow> 'f"
    and inWisdom :: "'f \<Rightarrow> bool"
    and exemplarFor :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> inWisdom (formOf x))"
      "(\<forall> x f. creature x \<longrightarrow> f = formOf x \<longrightarrow> inWisdom f \<longrightarrow> exemplarFor f x)"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> f. inWisdom f \<and> exemplarFor f x))"
  using assms by blast

lemma the_divine_good_as_universal_end:
  fixes divineGood :: "'f"
    and creature :: "'e \<Rightarrow> bool"
    and ownPerfection :: "'e \<Rightarrow> 'f"
    and seeks :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and likeness :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> seeks x (ownPerfection x))"
      "(\<forall> x. creature x \<longrightarrow> likeness (ownPerfection x) divineGood)"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> f. seeks x f \<and> likeness f divineGood))"
  using assms by blast

lemma creation_presupposes_no_independent_subject:
  fixes belongsToBeing produced presupposed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. belongsToBeing x \<longrightarrow> produced x)"
      "(\<forall> x. presupposed x \<longrightarrow> belongsToBeing x \<and> \<not> produced x)"
  shows "\<not> (\<exists> x. presupposed x)"
  using assms by blast

lemma making_from_matter_cannot_exhaust_universal_production:
  fixes createdThing fromMaterial :: "'e \<Rightarrow> bool"
    and independentMaterialFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. fromMaterial x \<longrightarrow> (\<exists> m. independentMaterialFor m x))"
      "(\<forall> m x. createdThing x \<longrightarrow> \<not> independentMaterialFor m x)"
  shows "(\<forall> x. createdThing x \<longrightarrow> \<not> fromMaterial x)"
  using assms by blast

lemma creation_as_a_real_relation_in_the_creature:
  fixes creation :: "'e"
    and change dependence presupposesSubject :: "'e \<Rightarrow> bool"
  assumes "change creation \<or> dependence creation"
      "(\<forall> x. change x \<longrightarrow> presupposesSubject x)"
      "\<not> presupposesSubject creation"
  shows "dependence creation \<and> \<not> change creation"
  using assms by blast

lemma what_is_created_properly_and_what_is_concreated:
  fixes subsists createdProperly accessory :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. createdProperly x \<longrightarrow> subsists x)"
      "(\<forall> x. accessory x \<longrightarrow> \<not> subsists x)"
  shows "(\<forall> x. accessory x \<longrightarrow> \<not> createdProperly x)"
  using assms by blast

lemma creation_excludes_an_independently_creating_instrument:
  fixes god :: "'e"
    and creates :: "'e \<Rightarrow> bool"
    and principal instrumental :: "'e \<Rightarrow> bool"
    and usesSubstrate :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> a. creates a \<longrightarrow> principal a \<or> instrumental a)"
      "(\<forall> a. principal a \<longrightarrow> creates a \<longrightarrow> a = god)"
      "(\<forall> a. instrumental a \<longrightarrow> (\<exists> m. usesSubstrate a m))"
      "(\<forall> a m. creates a \<longrightarrow> \<not> usesSubstrate a m)"
  shows "(\<forall> a. creates a \<longrightarrow> a = god)"
  using assms by blast

lemma one_creative_principle_common_to_the_persons:
  fixes father son spirit :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and powerFrom :: "'f \<Rightarrow> 'f"
    and creativePower :: "'e \<Rightarrow> 'f"
  assumes "nature father = nature son \<and> nature son = nature spirit"
      "(\<forall> p. creativePower p = powerFrom (nature p))"
  shows "creativePower father = creativePower son \<and> creativePower son = creativePower spirit"
  using assms by simp

lemma substance_form_and_order_as_a_trace:
  fixes creature :: "'e \<Rightarrow> bool"
    and substance form endOrder :: "'e \<Rightarrow> 'f"
    and fromFirst resemblesWord pointsToLove :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> fromFirst (substance x))"
      "(\<forall> x. creature x \<longrightarrow> resemblesWord (form x))"
      "(\<forall> x. creature x \<longrightarrow> pointsToLove (endOrder x))"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> a b c. fromFirst a \<and> resemblesWord b \<and> pointsToLove c))"
  using assms by blast

lemma natural_generation_presupposes_created_material:
  fixes generation creation :: "'e \<Rightarrow> bool"
    and changesMaterial uses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. generation x \<longrightarrow> (\<exists> m. changesMaterial x m))"
      "(\<forall> x m. changesMaterial x m \<longrightarrow> uses x m)"
      "(\<forall> x m. creation x \<longrightarrow> \<not> uses x m)"
  shows "(\<forall> x. generation x \<longrightarrow> \<not> creation x)"
  using assms by blast

lemma beginningless_duration_does_not_follow_necessarily:
  fixes willedAlways alwaysExists :: "'e \<Rightarrow> bool"
  assumes "(\<forall> h. alwaysExists h \<longrightarrow> willedAlways h)"
      "(\<exists> h. \<not> willedAlways h)"
  shows "\<not> ((\<forall> h. alwaysExists h))"
  using assms by blast

lemma the_temporal_beginning_is_received_in_faith:
  fixes beginning :: "'e"
    and fromEssence fromNecessaryWill demonstrated revealed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. demonstrated p \<longrightarrow> fromEssence p \<or> fromNecessaryWill p)"
      "\<not> fromEssence beginning"
      "\<not> fromNecessaryWill beginning"
      "revealed beginning"
  shows "revealed beginning \<and> \<not> demonstrated beginning"
  using assms by blast

lemma creation_of_time_excludes_an_earlier_created_time:
  fixes beginning :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and createdTime :: "'t \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> bool"
  assumes "(\<forall> t. createdTime t \<longrightarrow> included t)"
      "(\<forall> t. included t \<longrightarrow> \<not> earlier t beginning)"
  shows "\<not> (\<exists> t. createdTime t \<and> earlier t beginning)"
  using assms by blast

end
