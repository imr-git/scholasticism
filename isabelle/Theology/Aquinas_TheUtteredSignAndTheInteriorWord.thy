theory Aquinas_TheUtteredSignAndTheInteriorWord
  imports Aquinas_UnbegottenAndWithoutPersonalOrigin
begin

lemma the_objection_from_origen_requires_exclusive_metaphor_to_disqualify_a_personal_title:
  fixes words :: "'kind \<Rightarrow> bool"
    and figurative literal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> s. words s \<longrightarrow> figurative s"
    "\<forall> s. figurative s \<longrightarrow> \<not> literal s"
  shows "\<not> (\<exists> s. words s \<and> literal s)"
  using assms by blast

lemma an_essential_reading_of_knowledge_transfers_to_word_only_if_the_product_and_the_act_receive_the_same_classification:
  fixes act product :: "'kind"
    and essential personal :: "'kind \<Rightarrow> bool"
  assumes "essential act"
    "product = act"
    "\<forall> s. essential s \<longrightarrow> \<not> personal s"
  shows "essential product \<and> \<not> personal product"
  using assms by auto

lemma in_anselms_sense_every_person_speaks_but_the_single_essence_determines_one_content:
  fixes understands speaks :: "'person \<Rightarrow> bool"
    and essence content :: "'person \<Rightarrow> 'kind"
    and nature :: "'kind"
    and phrase :: "'kind \<Rightarrow> 'kind"
  assumes "\<forall> p. understands p"
    "\<forall> p. understands p \<longrightarrow> speaks p"
    "\<forall> p. essence p = nature"
    "\<forall> p. content p = phrase (essence p)"
  shows "(\<forall> p. speaks p) \<and> (\<forall> p q. content p = content q)"
  using assms by metis

lemma classifying_the_personal_word_as_the_effect_made_by_the_storm_would_conflict_with_his_uncreatedness:
  fixes effect :: "'kind"
    and made personal :: "'kind \<Rightarrow> bool"
  assumes "made effect"
    "\<forall> p. personal p \<longrightarrow> \<not> made p"
  shows "\<not> personal effect"
  using assms by blast

lemma the_correlates_in_augustines_account_distinguish_the_word_from_the_one_whose_word_he_is:
  fixes word father :: "'person"
    and fromSpeaker :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and personal :: "'person \<Rightarrow> bool"
  assumes "fromSpeaker word father"
    "\<forall> x y. fromSpeaker x y \<longrightarrow> personal x"
    "\<forall> x. \<not> fromSpeaker x x"
  shows "personal word \<and> word \<noteq> father"
  using assms by metis

lemma an_outward_sound_counts_as_a_word_through_its_signification_and_presupposes_an_interior_concept:
  fixes voiced noise concept imagined :: "'kind"
    and sound spokenWord :: "'kind \<Rightarrow> bool"
    and signifies drawnFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sound voiced \<and> sound noise"
    "signifies voiced concept \<and> drawnFrom voiced imagined"
    "\<forall> x. spokenWord x \<longleftrightarrow> sound x \<and> (\<exists> y. signifies x y)"
    "\<forall> y. \<not> signifies noise y"
  shows "(spokenWord voiced \<and> drawnFrom voiced imagined) \<and> \<not> spokenWord noise \<and> \<not> (\<forall> x. sound x \<longrightarrow> spokenWord x)"
  using assms by blast

lemma the_concept_prior_to_audible_and_imagined_sound_can_mark_an_origin_in_knowledge_without_a_temporal_voice:
  fixes word :: "'person"
    and mind :: "'kind"
    and conceptOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and marksOrigin personal sounded imagined :: "'person \<Rightarrow> bool"
  assumes "conceptOf word mind"
    "\<forall> x m. conceptOf x m \<longrightarrow> marksOrigin x"
    "\<forall> x. marksOrigin x \<longrightarrow> personal x"
    "\<not> sounded word \<and> \<not> imagined word"
  shows "(marksOrigin word \<and> personal word) \<and> \<not> (sounded word \<or> imagined word)"
  using the_word_signifies_a_personal_origin[where word=word and conceptOf=conceptOf and mind=mind and marksOrigin=marksOrigin and personalName=personal, OF assms(1-3)] assms(4) by blast

lemma a_royal_command_and_a_true_announcement_can_each_lend_the_name_word_to_a_deed_for_different_reasons:
  fixes announcement command event work :: "'kind"
    and signifies orders :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and transferred :: "'kind \<Rightarrow> bool"
  assumes "signifies announcement event \<and> \<not> orders announcement event"
    "orders command work"
    "\<forall> a x. signifies a x \<or> orders a x \<longrightarrow> transferred x"
  shows "(transferred event \<and> transferred work) \<and> \<not> (\<forall> a x. signifies a x \<longrightarrow> orders a x)"
  using assms by blast

lemma on_either_branch_of_the_manifestation_account_a_transferred_use_presupposes_a_proper_interior_word:
  fixes expressionTerm :: "'kind"
    and manifestedBy outwardSign signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and proper :: "'kind \<Rightarrow> bool"
  assumes "(\<exists> w. manifestedBy expressionTerm w \<and> proper w) \<or> (\<exists> s. outwardSign expressionTerm s)"
    "\<forall> s. outwardSign expressionTerm s \<longrightarrow> (\<exists> w. signifies s w \<and> proper w)"
  shows "\<exists> w. proper w"
  using assms by blast

lemma origens_objection_to_syllables_preserves_the_sons_subsistence_but_does_not_settle_aquinas_account_of_immanence:
  fixes son :: "'kind"
    and subsists manifests syllabic :: "'kind \<Rightarrow> bool"
  assumes "subsists son \<and> manifests son"
    "\<forall> x. syllabic x \<longrightarrow> \<not> subsists x"
  shows "(subsists son \<and> manifests son) \<and> \<not> syllabic son \<and> \<not> (\<forall> x. manifests x \<longrightarrow> syllabic x)"
  using assms by blast

lemma knowing_as_an_immanent_act_and_the_concept_formed_in_knowing_have_different_relations_to_origin:
  fixes act habit product :: "'kind"
    and originates consideredAbsolutely :: "'kind \<Rightarrow> bool"
  assumes "consideredAbsolutely act \<and> consideredAbsolutely habit"
    "\<forall> x. consideredAbsolutely x \<longrightarrow> \<not> originates x"
    "originates product"
  shows "product \<noteq> act \<and> product \<noteq> habit"
  using assms by metis

lemma perfect_knowledge_excludes_the_change_from_unformed_to_formed_thought_attributed_to_inquiry:
  fixes before after :: "'kind"
    and attained contemplates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. attained t"
    "\<forall> t. attained t \<longrightarrow> contemplates t"
  shows "contemplates after \<and> \<not> (\<not> attained before \<and> attained after)"
  using assms by blast

lemma a_word_may_express_each_divine_person_while_only_one_person_produces_it:
  fixes father son spirit :: "'person"
    and speaks expressed known :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. speaks p \<longleftrightarrow> p = father"
    "son \<noteq> father \<and> spirit \<noteq> father"
    "\<forall> p. known p"
    "\<forall> p. known p \<longrightarrow> expressed p"
  shows "(speaks father \<and> expressed father) \<and> (expressed son \<and> \<not> speaks son) \<and> (expressed spirit \<and> \<not> speaks spirit)"
  using assms by metis

lemma the_wind_can_execute_a_command_without_producing_the_personal_word:
  fixes wind effect word :: "'kind"
    and makes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and ordained :: "'kind \<Rightarrow> bool"
  assumes "makes wind effect \<and> ordained effect"
    "\<forall> a. \<not> makes a word"
  shows "(ordained effect \<and> effect \<noteq> word) \<and> \<not> makes wind word"
  using assms by metis

lemma begotten_wisdom_and_word_can_have_one_personal_referent_while_wisdom_is_common_to_father_and_son:
  fixes father son :: "'person"
    and bornWisdom word :: "'kind"
    and refers :: "'kind \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and wise :: "'kind \<Rightarrow> bool"
    and begotten :: "'person \<Rightarrow> bool"
  assumes "refers bornWisdom = son"
    "refers word = son"
    "begotten son"
    "nature son = nature father"
    "wise (nature son)"
    "\<not> begotten father"
  shows "refers bornWisdom = refers word \<and> begotten (refers bornWisdom) \<and> wise (nature father) \<and> \<not> (\<forall> x. wise (nature x) \<longrightarrow> begotten x)"
  using born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential[where father=father and son=son and bornWisdom=bornWisdom and word=word and refers=refers and nature=nature and wise=wise and begotten=begotten, OF assms] .

end
