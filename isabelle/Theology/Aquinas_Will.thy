theory Aquinas_Will
  imports Aquinas_Truth
begin

lemma life_and_an_intrinsic_source_of_operation:
  fixes animal :: "'e"
    and operationOf intrinsicTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and alive :: "'e \<Rightarrow> bool"
  assumes "(\<exists> f. operationOf f animal \<and> intrinsicTo f animal)"
      "(\<forall> x. alive x \<longleftrightarrow> (\<exists> f. operationOf f x \<and> intrinsicTo f x))"
  shows "alive animal \<and> ((\<forall> x. ((\<forall> f. operationOf f x \<longrightarrow> \<not> intrinsicTo f x)) \<longrightarrow> \<not> alive x))"
  using assms by blast

lemma life_denotes_the_subject_of_living_operations:
  fixes restingAnimal :: "'e"
    and hasIntrinsicPrinciple naturallyCapable currentlyActs living :: "'e \<Rightarrow> bool"
  assumes "hasIntrinsicPrinciple restingAnimal"
      "\<not> currentlyActs restingAnimal"
      "(\<forall> x. hasIntrinsicPrinciple x \<longrightarrow> naturallyCapable x)"
      "(\<forall> x. living x \<longleftrightarrow> naturallyCapable x)"
  shows "living restingAnimal \<and> \<not> currentlyActs restingAnimal"
  using assms by blast

lemma highest_life_through_independent_operation:
  fixes god :: "'e"
    and operative receivesForm receivesEnd :: "'e \<Rightarrow> bool"
    and independent :: "'e \<Rightarrow> bool"
  assumes "operative god"
      "\<not> receivesForm god"
      "\<not> receivesEnd god"
      "(\<forall> x. operative x \<longrightarrow> \<not> receivesForm x \<longrightarrow> \<not> receivesEnd x \<longrightarrow> independent x)"
  shows "independent god \<and> \<not> receivesEnd god"
  using assms by blast

lemma effects_in_the_divine_intellect_are_life:
  fixes made :: "'e \<Rightarrow> bool"
    and idea :: "'e \<Rightarrow> 'f"
    and divineUnderstanding divineLife :: "'f"
  assumes "(\<forall> x. made x \<longrightarrow> idea x = divineUnderstanding)"
      "divineUnderstanding = divineLife"
  shows "(\<forall> x. made x \<longrightarrow> idea x = divineLife)"
  using assms by metis

lemma the_divine_intellect_has_intellectual_appetite:
  fixes god :: "'e"
    and knowsPossessedGood delightsIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and good :: "'f"
    and hasWill :: "'e \<Rightarrow> bool"
  assumes "knowsPossessedGood god good"
      "(\<forall> x f. knowsPossessedGood x f \<longrightarrow> delightsIn x f)"
      "(\<forall> x f. delightsIn x f \<longrightarrow> hasWill x)"
  shows "delightsIn god good \<and> hasWill god"
  using assms by blast

lemma willing_perfection_and_its_communication:
  fixes god :: "'e"
    and creature participant willed :: "'e \<Rightarrow> bool"
    and orderedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "willed god"
      "(\<forall> x. creature x \<longrightarrow> participant x)"
      "(\<forall> x. participant x \<longrightarrow> willed x \<and> orderedTo x god)"
  shows "willed god \<and> ((\<forall> x. creature x \<longrightarrow> willed x \<and> orderedTo x god))"
  using assms by blast

lemma necessary_upon_supposition_and_absolute_necessity:
  fixes actualHistory otherHistory :: "'e"
    and now :: "'t"
    and wills :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "wills actualHistory now"
      "(\<forall> w t u. wills w t \<longrightarrow> wills w u)"
      "\<not> wills otherHistory now"
  shows "((\<forall> t. wills actualHistory t)) \<and> \<not> ((\<forall> w. wills w now))"
  using assms by blast

lemma the_first_agent_acts_by_will:
  fixes god :: "'e"
    and naturalOnly intellectual :: "'e \<Rightarrow> bool"
    and directs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "naturalOnly god \<or> intellectual god"
      "(\<forall> x. naturalOnly x \<longrightarrow> (\<exists> y. directs y x))"
      "(\<forall> y. \<not> directs y god)"
  shows "intellectual god"
  using assms by blast

lemma an_order_of_objects_without_causation_between_volitions:
  fixes endAct meansAct :: "'e"
    and means endTerm :: "'f"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and orderedTo :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "endAct = meansAct"
      "(\<forall> x. \<not> causes x x)"
      "orderedTo means endTerm"
  shows "orderedTo means endTerm \<and> \<not> causes endAct meansAct"
  using assms by blast

lemma interfering_causes_remain_within_universal_order:
  fixes occurs :: "'e \<Rightarrow> bool"
    and particular universal :: "'f \<Rightarrow> bool"
    and produces :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and withinOrder :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. occurs x \<longrightarrow> (\<exists> c. particular c \<and> produces c x))"
      "(\<forall> c. particular c \<longrightarrow> universal c)"
      "(\<forall> c x. universal c \<longrightarrow> produces c x \<longrightarrow> withinOrder x)"
  shows "(\<forall> x. occurs x \<longrightarrow> withinOrder x)"
  using assms by blast

lemma unchanging_good_and_knowledge_exclude_change_of_will:
  fixes god :: "'e"
    and willChanges goodChanges appraisalChanges :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. willChanges x \<longrightarrow> goodChanges x \<or> appraisalChanges x)"
      "\<not> goodChanges god"
      "\<not> appraisalChanges god"
  shows "\<not> willChanges god"
  using assms by blast

lemma contingency_of_the_mode_willed:
  fixes intendedContingently :: "'e \<Rightarrow> bool"
    and appoints :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and contingentCause :: "'f \<Rightarrow> bool"
    and occursContingently :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. intendedContingently x \<longrightarrow> (\<exists> c. appoints c x \<and> contingentCause c))"
      "(\<forall> c x. appoints c x \<longrightarrow> contingentCause c \<longrightarrow> occursContingently x)"
  shows "(\<forall> x. intendedContingently x \<longrightarrow> (\<exists> c. appoints c x \<and> occursContingently x))"
  using assms by blast

lemma evil_as_such_and_an_accompanying_loss:
  fixes evilAsSuch goodAspect chosen :: "'e \<Rightarrow> bool"
    and accompanies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. chosen x \<longrightarrow> goodAspect x)"
      "(\<forall> x. evilAsSuch x \<longrightarrow> \<not> goodAspect x)"
      "(\<exists> g l. chosen g \<and> accompanies l g)"
  shows "((\<forall> x. evilAsSuch x \<longrightarrow> \<not> chosen x)) \<and> ((\<exists> g l. goodAspect g \<and> accompanies l g))"
  using assms by blast

lemma freedom_with_respect_to_created_goods:
  fixes god :: "'e"
    and willed necessary freeChoice :: "'e \<Rightarrow> bool"
  assumes "necessary god"
      "(\<forall> x. x \<noteq> god \<longrightarrow> willed x \<longrightarrow> \<not> necessary x)"
      "(\<forall> x. willed x \<longrightarrow> \<not> necessary x \<longrightarrow> freeChoice x)"
  shows "necessary god \<and> ((\<forall> x. x \<noteq> god \<longrightarrow> willed x \<longrightarrow> freeChoice x))"
  using assms by blast

lemma signs_receive_the_name_of_the_act:
  fixes command :: "'e"
    and volition :: "'f"
    and signs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and conventionallyDiscloses figurativelyNamed :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "conventionallyDiscloses command volition"
      "(\<forall> x f. conventionallyDiscloses x f \<longrightarrow> signs x f)"
      "(\<forall> x f. signs x f \<longrightarrow> figurativelyNamed x f)"
  shows "signs command volition \<and> figurativelyNamed command volition"
  using assms by blast

lemma five_signs_from_modes_of_manifestation:
  fixes sign own directed direct indirect binding persuasive positive negative :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. sign x \<longrightarrow> own x \<or> directed x)"
      "(\<forall> x. own x \<longrightarrow> direct x \<or> indirect x)"
      "(\<forall> x. directed x \<longrightarrow> binding x \<or> persuasive x)"
      "(\<forall> x. binding x \<longrightarrow> positive x \<or> negative x)"
  shows "(\<forall> x. sign x \<longrightarrow> direct x \<or> indirect x \<or> positive x \<or> negative x \<or> persuasive x)"
  using assms by blast

end
