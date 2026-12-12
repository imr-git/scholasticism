theory Aquinas_ImageAndInnocence
  imports Aquinas_HumanOrigins
begin

lemma derivative_likeness_can_be_an_imperfect_image:
  fixes human god :: "'e"
    and resembles fromExemplar image perfect equalInPerfection :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "resembles human god"
      "fromExemplar human god"
      "(\<forall> x y. resembles x y \<longrightarrow> fromExemplar x y \<longrightarrow> image x y)"
      "(\<forall> x y. perfect x y \<longrightarrow> equalInPerfection x y)"
      "\<not> equalInPerfection human god"
  shows "image human god \<and> \<not> perfect human god"
  using assms by blast

lemma being_and_life_alone_do_not_constitute_the_divine_image:
  fixes plant :: "'e"
    and lives intellectual image :: "'e \<Rightarrow> bool"
  assumes "lives plant"
      "\<not> intellectual plant"
      "(\<forall> x. image x \<longrightarrow> intellectual x)"
  shows "lives plant \<and> \<not> image plant"
  using assms by blast

lemma the_principal_and_secondary_rankings_of_images_can_differ:
  fixes angel human :: "'e"
    and intellectualRank secondaryAnalogy closerAsImage :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "intellectualRank angel human"
      "secondaryAnalogy human angel"
      "(\<forall> x y. intellectualRank x y \<longrightarrow> closerAsImage x y)"
  shows "closerAsImage angel human \<and> secondaryAnalogy human angel"
  using assms by blast

lemma the_natural_image_is_universal_while_glory_is_a_further_perfection:
  fixes human capableOfGod naturalImage perfectLove gloriousImage :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. human x \<longrightarrow> capableOfGod x)"
      "(\<forall> x. capableOfGod x \<longrightarrow> naturalImage x)"
      "(\<forall> x. gloriousImage x \<longrightarrow> perfectLove x)"
      "(\<exists> x. human x \<and> \<not> perfectLove x)"
  shows "((\<forall> x. human x \<longrightarrow> naturalImage x)) \<and> \<not> ((\<forall> x. human x \<longrightarrow> gloriousImage x))"
  using assms by blast

lemma a_likeness_of_intellectual_nature_can_represent_procession:
  fixes mind :: "'e"
    and imitatesNature wordAndLove representsPersons :: "'e \<Rightarrow> bool"
  assumes "imitatesNature mind"
      "(\<forall> x. imitatesNature x \<longrightarrow> wordAndLove x)"
      "(\<forall> x. wordAndLove x \<longrightarrow> representsPersons x)"
  shows "imitatesNature mind \<and> representsPersons mind"
  using assms by blast

lemma a_trace_of_divine_art_can_fall_short_of_the_image:
  fixes body mind :: "'e"
    and ordered signOfArt image intellectual :: "'e \<Rightarrow> bool"
  assumes "ordered body"
      "(\<forall> x. ordered x \<longrightarrow> signOfArt x)"
      "\<not> intellectual body"
      "(\<forall> x. image x \<longrightarrow> intellectual x)"
      "image mind"
  shows "signOfArt body \<and> \<not> image body \<and> image mind"
  using assms by blast

lemma the_order_from_knowledge_to_word_and_love_is_manifest_in_act:
  fixes knowledge word love :: "'e"
    and proceedsFrom dependentOn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "proceedsFrom word knowledge"
      "proceedsFrom love word"
      "(\<forall> x y. proceedsFrom x y \<longrightarrow> dependentOn x y)"
      "(\<forall> x y z. dependentOn x y \<longrightarrow> dependentOn y z \<longrightarrow> dependentOn x z)"
  shows "dependentOn love knowledge"
  using assms by blast

lemma self_knowledge_can_reach_the_exemplar_indirectly:
  fixes mind god :: "'e"
    and imageOf beholds reachesIndirectly :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "beholds mind mind"
      "imageOf mind god"
      "(\<forall> x y z. beholds x y \<longrightarrow> imageOf y z \<longrightarrow> reachesIndirectly x z)"
  shows "reachesIndirectly mind god"
  using assms by blast

lemma likeness_can_be_more_extensive_than_image:
  fixes creature :: "'e"
    and like image commonPerfection copiesSpecies :: "'e \<Rightarrow> bool"
  assumes "commonPerfection creature"
      "(\<forall> x. commonPerfection x \<longrightarrow> like x)"
      "(\<forall> x. image x \<longrightarrow> copiesSpecies x)"
      "\<not> copiesSpecies creature"
  shows "like creature \<and> \<not> image creature"
  using assms by blast

lemma the_original_possibility_of_falling_excludes_ordinary_beatific_vision:
  fixes adam :: "'e"
    and seesEssence cannotTurn falls :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. seesEssence x \<longrightarrow> cannotTurn x)"
      "(\<forall> x. cannotTurn x \<longrightarrow> \<not> falls x)"
      "falls adam"
  shows "\<not> seesEssence adam"
  using assms by blast

lemma knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence:
  fixes adam :: "'e"
    and perfectsAngelKnowledge sufficientLikeness naturalEmbodied :: "'e \<Rightarrow> bool"
  assumes "naturalEmbodied adam"
      "(\<forall> x. naturalEmbodied x \<longrightarrow> \<not> sufficientLikeness x)"
      "(\<forall> x. perfectsAngelKnowledge x \<longrightarrow> sufficientLikeness x)"
  shows "\<not> perfectsAngelKnowledge adam"
  using assms by blast

lemma knowledge_needed_for_governance_does_not_extend_to_arbitrary_particulars:
  fixes practicalTeaching stones :: "'e"
    and necessaryForOffice possessed naturallyDiscoverable :: "'e \<Rightarrow> bool"
  assumes "necessaryForOffice practicalTeaching"
      "(\<forall> f. necessaryForOffice f \<longrightarrow> possessed f)"
      "(\<forall> f. possessed f \<longrightarrow> necessaryForOffice f \<or> naturallyDiscoverable f)"
      "\<not> necessaryForOffice stones \<and> \<not> naturallyDiscoverable stones"
  shows "possessed practicalTeaching \<and> \<not> possessed stones"
  using assms by blast

lemma original_rectitude_excludes_error_from_a_disordered_lower_power:
  fixes adam :: "'e"
    and deceived lowerInterference rectitude :: "'e \<Rightarrow> bool"
  assumes "rectitude adam"
      "(\<forall> x. deceived x \<longrightarrow> lowerInterference x)"
      "(\<forall> x. rectitude x \<longrightarrow> \<not> lowerInterference x)"
  shows "\<not> deceived adam"
  using assms by blast

lemma original_subordination_requires_a_supernatural_gift:
  fixes adam :: "'e"
    and completeOrder naturallySufficient grace :: "'e \<Rightarrow> bool"
  assumes "completeOrder adam"
      "\<not> naturallySufficient adam"
      "(\<forall> x. completeOrder x \<longrightarrow> naturallySufficient x \<or> grace x)"
  shows "grace adam"
  using assms by blast

lemma innocence_allows_joy_and_excludes_distress:
  fixes state :: "'e"
    and presentGood presentEvil joy distress :: "'e \<Rightarrow> bool"
  assumes "presentGood state"
      "\<not> presentEvil state"
      "(\<forall> s. presentGood s \<longrightarrow> joy s)"
      "(\<forall> s. distress s \<longrightarrow> presentEvil s)"
  shows "joy state \<and> \<not> distress state"
  using assms by blast

lemma a_conditional_virtue_can_be_present_without_its_exercise:
  fixes virtuous :: "'e"
    and disposedToRepent hasSinned repents :: "'e \<Rightarrow> bool"
  assumes "disposedToRepent virtuous"
      "\<not> hasSinned virtuous"
      "(\<forall> x. repents x \<longrightarrow> hasSinned x)"
  shows "disposedToRepent virtuous \<and> \<not> repents virtuous"
  using assms by blast

lemma merit_can_be_compared_by_grace_and_by_relative_difficulty:
  fixes innocent fallen :: "'e"
    and moreGrace greaterDifficulty higherByGrace higherByEffort :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "moreGrace innocent fallen"
      "greaterDifficulty fallen innocent"
      "(\<forall> x y. moreGrace x y \<longrightarrow> higherByGrace x y)"
      "(\<forall> x y. greaterDifficulty x y \<longrightarrow> higherByEffort x y)"
  shows "higherByGrace innocent fallen \<and> higherByEffort fallen innocent"
  using assms by blast

end
