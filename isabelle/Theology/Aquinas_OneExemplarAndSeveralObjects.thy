theory Aquinas_OneExemplarAndSeveralObjects
  imports Aquinas_TheReachOfKnowledgeThroughACause
begin

lemma inferring_a_separate_created_species_for_each_creature_requires_a_specific_account_of_assimilation:
  fixes creature :: "'kind"
    and known assimilated properSpecies :: "'kind \<Rightarrow> bool"
  assumes "known creature"
    "\<forall> k. known k \<longrightarrow> assimilated k"
    "\<forall> k. assimilated k \<longrightarrow> properSpecies k"
  shows "properSpecies creature"
  using assms by auto

lemma from_a_retained_image_after_rapture_to_an_image_during_it_requires_a_temporal_bridge:
  fixes heard :: "'kind"
    and recalls laterImage usedDuring :: "'kind \<Rightarrow> bool"
  assumes "recalls heard"
    "\<forall> k. recalls k \<longrightarrow> laterImage k"
    "\<forall> k. laterImage k \<longrightarrow> usedDuring k"
  shows "laterImage heard \<and> usedDuring heard"
  using assms by auto

lemma the_mirror_argument_locates_the_common_form_in_the_mirror_and_its_disclosed_contents:
  fixes mirror content essence :: "'kind"
    and medium :: "'kind \<Rightarrow> 'kind"
    and appearsIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "medium mirror = essence"
    "appearsIn content mirror"
    "\<forall> k m. appearsIn k m \<longrightarrow> medium k = medium m"
  shows "medium content = essence"
  using assms(1,2) assms(3)[rule_format, of content mirror] by simp

lemma a_knower_may_encounter_the_same_person_in_person_or_in_a_portrait_under_two_distinct_forms:
  fixes direct portrait person :: "'kind"
    and intended immediateForm :: "'kind \<Rightarrow> 'kind"
  assumes "intended direct = person \<and> intended portrait = person"
    "immediateForm direct \<noteq> immediateForm portrait"
  shows "intended direct = intended portrait \<and> direct \<noteq> portrait"
  using assms by auto

lemma union_with_the_exemplar_supplies_assimilation_to_each_content_actually_seen_there:
  fixes essence :: "'kind"
    and seen :: "'person \<Rightarrow> bool"
    and likenessIn medium :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and joined :: "'kind \<Rightarrow> bool"
    and assimilated :: "'person \<Rightarrow> bool"
  assumes "joined essence"
    "\<forall> x. seen x \<longrightarrow> likenessIn x essence"
    "\<forall> x f. likenessIn x f \<longrightarrow> joined f \<longrightarrow> medium x f"
    "\<forall> x. medium x essence \<longrightarrow> assimilated x"
  shows "\<forall> x. seen x \<longrightarrow> medium x essence \<and> assimilated x"
  using things_seen_in_the_word_share_one_medium[OF assms(1,2,3)] assms(4) by blast

lemma producing_a_later_species_from_an_earlier_act_does_not_make_the_later_species_its_original_medium:
  fixes rapture memory essence createdImage :: "'kind"
    and sourceOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and medium :: "'kind \<Rightarrow> 'kind"
  assumes "sourceOf rapture memory"
    "medium rapture = essence"
    "medium memory = createdImage"
    "essence \<noteq> createdImage"
  shows "sourceOf rapture memory \<and> medium rapture \<noteq> medium memory"
  using assms by auto

lemma aristotles_one_actual_intellection_excludes_two_objects_only_if_each_requires_an_act_of_its_own:
  fixes first second :: "'kind"
    and simultaneous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> x y. simultaneous x y \<longrightarrow> x = y"
  shows "\<not> simultaneous first second"
  using assms by auto

lemma a_temporal_rule_for_all_angelic_intellection_would_include_what_angels_see_in_the_word:
  fixes act :: "'kind"
    and inWord angelic temporal successive :: "'kind \<Rightarrow> bool"
  assumes "inWord act \<and> angelic act"
    "\<forall> k. angelic k \<longrightarrow> temporal k"
    "\<forall> k. temporal k \<longrightarrow> successive k"
  shows "inWord act \<and> successive act"
  using assms by auto

lemma augustines_single_view_excludes_the_shifting_of_attention_between_these_contents:
  fixes first second :: "'kind"
    and withinVision :: "'kind \<Rightarrow> bool"
    and singleView shifts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "withinVision first \<and> withinVision second"
    "\<forall> x y. withinVision x \<longrightarrow> withinVision y \<longrightarrow> singleView x y"
    "\<forall> x y. singleView x y \<longrightarrow> \<not> shifts x y"
  shows "singleView first second \<and> \<not> shifts first second"
  using assms by auto

lemma augustines_reservation_does_not_make_a_transformed_creature_equal_to_the_creator:
  fixes p :: "'person"
    and created grantedView receivedForm equalsDivine :: "'person \<Rightarrow> bool"
  assumes "created p"
    "\<forall> q. created q \<longrightarrow> grantedView q \<longrightarrow> receivedForm q"
    "\<forall> q. receivedForm q \<longrightarrow> \<not> equalsDivine q"
    "\<forall> q. created q \<longrightarrow> \<not> grantedView q \<longrightarrow> \<not> equalsDivine q"
  shows "\<not> equalsDivine p"
  using assms by auto

lemma the_one_essence_from_article_nine_supplies_the_common_form_for_simultaneous_vision:
  fixes essence :: "'kind"
    and seen :: "'person \<Rightarrow> bool"
    and medium likenessIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and joined :: "'kind \<Rightarrow> bool"
    and together :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "joined essence"
    "\<forall> x. seen x \<longrightarrow> likenessIn x essence"
    "\<forall> x f. likenessIn x f \<longrightarrow> joined f \<longrightarrow> medium x f"
    "\<forall> f x y. medium x f \<longrightarrow> medium y f \<longrightarrow> together x y"
  shows "\<forall> x y. seen x \<longrightarrow> seen y \<longrightarrow> together x y"
  using objects_seen_together_in_the_word[OF things_seen_in_the_word_share_one_medium[OF assms(1,2,3)] assms(4)] .

lemma wall_and_roof_can_be_understood_under_one_form_of_house:
  fixes wall roof house :: "'kind"
    and underForm jointly :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "underForm wall house \<and> underForm roof house"
    "wall \<noteq> roof"
    "\<forall> f x y. underForm x f \<longrightarrow> underForm y f \<longrightarrow> jointly x y"
  shows "jointly wall roof \<and> \<not> (\<forall> x y. jointly x y \<longrightarrow> x = y)"
  using assms(1,2) assms(3)[rule_format, where f=house and x=wall and y=roof] by blast

lemma successive_natural_acts_and_joint_vision_in_the_word_can_belong_to_one_angel_under_distinct_modes:
  fixes natural beatific angel :: "'kind"
    and subject :: "'kind \<Rightarrow> 'kind"
    and successive :: "'kind \<Rightarrow> bool"
  assumes "subject natural = angel \<and> subject beatific = angel"
    "successive natural \<and> \<not> successive beatific"
  shows "subject natural = subject beatific \<and> natural \<noteq> beatific"
  using assms by auto

end
