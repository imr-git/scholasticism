theory Aquinas_OriginWithinAnIntellectualAgent
  imports Aquinas_TheCommonObjectAndItsUnequalEnjoyment
begin

lemma a_strictly_outward_reading_of_procession_is_excluded_by_immobility_and_absence_of_an_external_terminus:
  fixes divine procession localMotion external :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. procession p \<longrightarrow> localMotion p \<or> external p"
    "\<forall> p. divine p \<longrightarrow> \<not> localMotion p"
    "\<forall> p. divine p \<longrightarrow> \<not> external p"
  shows "\<not> (\<exists> p. divine p \<and> procession p)"
  using assms by auto

lemma essential_diversity_would_exclude_a_procession_if_origin_were_always_a_difference_of_nature:
  fixes divine :: "'person \<Rightarrow> bool"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p q. origin p q \<longrightarrow> nature p \<noteq> nature q"
    "\<forall> p q. divine p \<longrightarrow> divine q \<longrightarrow> nature p = nature q"
  shows "\<not> (\<exists> p q. divine p \<and> divine q \<and> origin p q)"
  using assms by auto

lemma the_first_principle_cannot_proceed_from_another_if_every_origin_supplies_a_prior_external_cause:
  fixes first :: "'kind"
    and origin externalCause :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p q. origin p q \<longrightarrow> externalCause q p"
    "\<forall> c. \<not> externalCause c first"
  shows "\<not> (\<exists> x. origin first x)"
  using assms by auto

lemma johns_language_of_coming_forth_and_being_sent_can_refer_to_distinct_relations_without_inequality_of_nature:
  fixes father son :: "'person"
    and origin mission :: "'kind"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
    and temporal :: "'kind \<Rightarrow> bool"
  assumes "sends father son"
    "nature father = nature son"
    "temporal mission"
    "\<not> temporal origin"
  shows "origin \<noteq> mission \<and> \<not> (\<forall> p q. sends p q \<longrightarrow> nature p \<noteq> nature q)"
  using a_mission_can_manifest_origin_without_inferior_nature[where father=father and son=son and sends=sends and nature=nature, OF assms(1,2)] assms(3,4) by metis

lemma the_sons_divine_title_and_the_spirits_temple_exclude_the_two_created_termini_on_the_determinations_reading:
  fixes son spirit :: "'kind"
    and trueGod templeOwner created :: "'kind \<Rightarrow> bool"
  assumes "trueGod son"
    "templeOwner spirit"
    "\<forall> p. templeOwner p \<longrightarrow> trueGod p"
    "\<forall> p. trueGod p \<longrightarrow> \<not> created p"
  shows "(trueGod son \<and> trueGod spirit) \<and> \<not> created son \<and> \<not> created spirit"
  using assms by auto

lemma the_order_of_the_sons_action_toward_the_fathers_action_excludes_identifying_the_two_personal_subjects:
  fixes father son :: "'person"
    and work :: "'kind"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromPerson son father"
    "\<forall> p. \<not> fromPerson p p"
    "acts father work"
    "\<forall> w. acts father w \<longrightarrow> acts son w"
  shows "son \<noteq> father \<and> (\<exists> w. acts father w \<and> acts son w)"
  using assms by auto

lemma the_inner_word_and_its_audible_sign_can_correspond_while_only_the_word_remains_in_the_speaker:
  fixes divineWord thought sound :: "'kind"
    and proceeds external immanent :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proceeds divineWord"
    "\<forall> p. proceeds p \<longrightarrow> external p \<or> immanent p"
    "\<not> external divineWord"
    "immanent thought \<and> external sound"
    "\<forall> p. external p \<longrightarrow> \<not> immanent p"
    "signifies sound thought"
  shows "(proceeds divineWord \<and> immanent divineWord) \<and> (signifies sound thought \<and> sound \<noteq> thought)"
  using revealed_procession_is_immanent[where word=divineWord and proceeds=proceeds and external=external and immanent=immanent, OF assms(1-3)] assms(4-6) by metis

lemma an_immanent_intelligible_origin_falls_outside_the_disjunction_used_in_the_objection_from_motion:
  fixes word :: "'kind"
    and proceeds stays localMotion passesOut :: "'kind \<Rightarrow> bool"
  assumes "proceeds word \<and> stays word"
    "\<forall> p. stays p \<longrightarrow> \<not> localMotion p \<and> \<not> passesOut p"
  shows "\<not> (\<forall> p. proceeds p \<longrightarrow> localMotion p \<or> passesOut p)"
  using assms by auto

lemma the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin:
  fixes father word :: "'person"
    and nature expressed :: "'person \<Rightarrow> 'kind"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "origin word father"
    "expressed word = nature father"
    "nature word = expressed word"
  shows "(origin word father \<and> nature word = nature father) \<and> \<not> (\<forall> p q. origin p q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by auto

lemma the_builders_internal_conception_can_explain_his_external_work_without_being_an_external_cause_of_the_builder:
  fixes builder :: "'person"
    and plan house :: "'kind"
    and knows makes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and governs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and causesBuilder :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knows builder plan"
    "makes builder house \<and> governs plan house"
    "\<not> causesBuilder plan builder"
  shows "(\<exists> p. knows builder p \<and> governs p house \<and> \<not> causesBuilder p builder) \<and> makes builder house"
  using assms by blast

end
