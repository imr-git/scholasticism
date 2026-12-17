theory Aquinas_TertiaPassion
  imports Aquinas_TertiaTeachingAndSigns
begin

lemma necessity_under_an_ordinance_does_not_establish_absolute_necessity:
  fixes actual alternative :: "'e"
    and ordained passion :: "'e \<Rightarrow> bool"
  assumes "ordained actual"
      "(\<forall> w. ordained w \<longrightarrow> passion w)"
      "\<not> passion alternative"
  shows "passion actual \<and> \<not> ((\<forall> w. passion w))"
  using assms by blast

lemma alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree:
  fixes alternative :: "'e"
    and possibleToGod savedByAnotherWay keepsSameDecree passion :: "'e \<Rightarrow> bool"
  assumes "possibleToGod alternative"
      "savedByAnotherWay alternative"
      "(\<forall> w. savedByAnotherWay w \<longrightarrow> \<not> passion w)"
      "(\<forall> w. keepsSameDecree w \<longrightarrow> passion w)"
  shows "possibleToGod alternative \<and> \<not> keepsSameDecree alternative"
  using assms by blast

lemma a_mode_of_deliverance_can_secure_additional_goods_beyond_remission:
  fixes passion :: "'e"
    and remits revealsLove teachesVirtue :: "'e \<Rightarrow> bool"
  assumes "remits passion"
      "revealsLove passion"
      "teachesVirtue passion"
  shows "(\<exists> x. remits x \<and> revealsLove x \<and> teachesVirtue x)"
  using assms by blast

lemma a_type_and_an_exemplar_can_supply_distinct_grounds_for_the_same_mode_of_death:
  fixes cross :: "'e"
    and exemplifiesCourage fulfillsTypes :: "'e \<Rightarrow> bool"
  assumes "exemplifiesCourage cross"
      "fulfillsTypes cross"
  shows "(\<exists> x. exemplifiesCourage x \<and> fulfillsTypes x)"
  using assms by blast

lemma suffering_in_each_class_does_not_entail_suffering_every_individual_kind:
  fixes category :: "'e \<Rightarrow> 'f"
    and endured :: "'e \<Rightarrow> bool"
    and omitted :: "'e"
  assumes "(\<forall> c. (\<exists> k. category k = c \<and> endured k))"
      "\<not> endured omitted"
  shows "((\<forall> c. (\<exists> k. category k = c \<and> endured k))) \<and> \<not> ((\<forall> k. endured k))"
  using assms by blast

lemma joint_bodily_and_interior_causes_enter_the_comparison_of_sorrow:
  fixes passion :: "'e"
    and acuteBodilyPain intenseInteriorSorrow noMitigation :: "'e \<Rightarrow> bool"
  assumes "acuteBodilyPain passion"
      "intenseInteriorSorrow passion"
      "noMitigation passion"
  shows "(\<exists> x. acuteBodilyPain x \<and> intenseInteriorSorrow x \<and> noMitigation x)"
  using assms by blast

lemma suffering_through_a_common_subject_does_not_imply_each_powers_object_is_painful:
  fixes higher lower :: "'e"
    and affectedInSubject affectedInOwnObject :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. affectedInSubject p)"
      "\<not> affectedInOwnObject higher"
      "affectedInOwnObject lower"
  shows "affectedInSubject higher \<and> \<not> affectedInOwnObject higher \<and> affectedInOwnObject lower"
  using assms by blast

lemma higher_fruition_and_lower_suffering_can_coexist_in_one_subject:
  fixes christ :: "'e"
    and higherFruition lowerPain lowerPainImpedesFruition :: "'e \<Rightarrow> bool"
  assumes "higherFruition christ"
      "lowerPain christ"
      "\<not> lowerPainImpedesFruition christ"
  shows "higherFruition christ \<and> lowerPain christ \<and> \<not> lowerPainImpedesFruition christ"
  using assms by blast

lemma the_chosen_time_of_suffering_follows_the_previously_attributed_voluntary_order:
  fixes occasion :: "'e"
    and subjectToVoluntaryChoice fittinglyOrdained rightTime :: "'e \<Rightarrow> bool"
  assumes "subjectToVoluntaryChoice occasion"
      "(\<forall> x. subjectToVoluntaryChoice x \<longrightarrow> fittinglyOrdained x)"
      "(\<forall> x. fittinglyOrdained x \<longrightarrow> rightTime x)"
  shows "rightTime occasion"
  using assms by blast

lemma a_single_providential_principle_can_apply_to_the_time_and_the_place:
  fixes time place :: "'e"
    and divinelyDisposed fitting :: "'e \<Rightarrow> bool"
  assumes "divinelyDisposed time"
      "divinelyDisposed place"
      "(\<forall> x. divinelyDisposed x \<longrightarrow> fitting x)"
  shows "fitting time \<and> fitting place"
  using assms by blast

lemma the_same_external_placement_can_bear_opposed_intentions:
  fixes enemies providence :: "'e"
    and concernSameEvent intendsDisgrace signifiesJudgment :: "'e \<Rightarrow> bool"
  assumes "concernSameEvent enemies \<and> intendsDisgrace enemies"
      "concernSameEvent providence \<and> signifiesJudgment providence"
  shows "((\<exists> x. concernSameEvent x \<and> intendsDisgrace x)) \<and> ((\<exists> y. concernSameEvent y \<and> signifiesJudgment y))"
  using assms by blast

lemma the_one_person_can_suffer_in_one_nature_while_the_other_is_impassible:
  fixes word :: "'e"
    and humanity divinity :: "'f"
    and suffersIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and impassible :: "'f \<Rightarrow> bool"
  assumes "suffersIn word humanity"
      "impassible divinity"
      "(\<forall> x n. suffersIn x n \<longrightarrow> \<not> impassible n)"
  shows "((\<exists> n. suffersIn word n)) \<and> \<not> suffersIn word divinity"
  using assms by blast

lemma voluntary_nonprevention_and_direct_infliction_have_different_agents:
  fixes aggressor christ :: "'e"
    and directlyInflicts mayPrevent freelyDoesNotPrevent :: "'e \<Rightarrow> bool"
  assumes "directlyInflicts aggressor"
      "mayPrevent christ"
      "freelyDoesNotPrevent christ"
  shows "((\<exists> x. directlyInflicts x)) \<and> ((\<exists> y. mayPrevent y \<and> freelyDoesNotPrevent y))"
  using assms by blast

lemma an_act_of_obedience_can_answer_the_disobedience_at_issue_in_restoration:
  fixes firstAdam christ :: "'e"
    and disobeys obeys repairsDisobedience :: "'e \<Rightarrow> bool"
  assumes "disobeys firstAdam"
      "obeys christ"
      "(\<forall> x y. disobeys x \<longrightarrow> obeys y \<longrightarrow> repairsDisobedience y)"
  shows "repairsDisobedience christ"
  using assms by blast

lemma the_fathers_delivery_and_the_sons_consent_can_hold_together:
  fixes event :: "'e"
    and foreordained graceMovesWill freelyAccepted notShielded :: "'e \<Rightarrow> bool"
  assumes "foreordained event"
      "graceMovesWill event"
      "(\<forall> x. graceMovesWill x \<longrightarrow> freelyAccepted x)"
      "notShielded event"
  shows "foreordained event \<and> freelyAccepted event \<and> notShielded event"
  using assms by blast

lemma the_sources_narrative_sequence_and_its_typological_reading_are_distinct:
  fixes initial later :: "'e"
    and narrativelyPrecedes figurativelyPrecedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "narrativelyPrecedes initial later"
      "(\<forall> x y. narrativelyPrecedes x y \<longrightarrow> figurativelyPrecedes x y)"
  shows "figurativelyPrecedes initial later"
  using assms by blast

lemma recognition_of_one_title_and_knowledge_of_divinity_are_distinct_claims:
  fixes agent :: "'e"
    and recognizesMessiah knowsDivinity :: "'e \<Rightarrow> bool"
  assumes "recognizesMessiah agent"
      "\<not> knowsDivinity agent"
  shows "\<not> ((\<forall> x. recognizesMessiah x \<longrightarrow> knowsDivinity x))"
  using assms by blast

lemma deliberately_maintained_ignorance_and_unavoidable_ignorance_differ_as_excuses:
  fixes first second :: "'e"
    and culpablyAvoidsKnowledge lacksAccess mitigatedByIgnorance :: "'e \<Rightarrow> bool"
  assumes "culpablyAvoidsKnowledge first"
      "lacksAccess second"
      "(\<forall> x. culpablyAvoidsKnowledge x \<longrightarrow> \<not> mitigatedByIgnorance x)"
      "(\<forall> x. lacksAccess x \<longrightarrow> mitigatedByIgnorance x)"
  shows "\<not> mitigatedByIgnorance first \<and> mitigatedByIgnorance second"
  using assms by blast

end
