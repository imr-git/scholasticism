theory Aquinas_SupplementPublicJudgmentAndEnumeration
  imports Aquinas_SupplementConscienceAndEvidence
begin

lemma angelic_ignorance_of_an_undisclosed_free_thought_sets_a_bound_only_on_the_corresponding_natural_mode:
  fixes thought :: "'kind"
    and angelicNatural sign direct humanNatural :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. angelicNatural t \<longrightarrow> sign t \<or> direct t"
    "\<forall> t. \<not> direct t"
    "\<not> sign thought"
    "\<forall> t. humanNatural t \<longrightarrow> angelicNatural t"
  shows "\<not> humanNatural thought"
  using signs_of_thought_and_unmanifested_free_thought[where readsNaturally=angelicNatural and signOf=sign and knowsWillDirectly=direct] assms by blast

lemma excluding_three_modes_for_one_witness_defeats_a_claim_of_universal_knowledge_only_if_the_list_is_exhaustive:
  fixes witness :: "'person"
    and deed :: "'kind"
    and direct inCause inEffect knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p d. knows p d \<longrightarrow> direct p d \<or> inCause p d \<or> inEffect p d"
    "\<not> direct witness deed \<and> \<not> inCause witness deed \<and> \<not> inEffect witness deed"
  shows "\<not> (\<forall> p d. knows p d)"
  using assms(1)[rule_format, of witness deed] assms(2) by blast

lemma a_warning_about_public_shame_does_not_exclude_disclosure_of_confessed_deeds_without_an_exclusive_link_to_negligence:
  fixes deed :: "'kind"
    and confessed neglected disclosed :: "'kind \<Rightarrow> bool"
  assumes "confessed deed"
    "\<forall> d. confessed d \<longrightarrow> \<not> neglected d"
    "\<forall> d. disclosed d \<longrightarrow> neglected d"
  shows "\<not> disclosed deed"
  using assms by auto

lemma the_claim_that_public_knowledge_reduces_shame_relies_on_every_comparison_with_companions_giving_relief:
  fixes publicNews knowsCompanions reducedShame :: "bool"
  assumes "publicNews \<longrightarrow> knowsCompanions"
    "knowsCompanions \<longrightarrow> reducedShame"
    "\<not> reducedShame"
  shows "\<not> publicNews"
  using assms by auto

lemma the_gloss_on_hidden_things_includes_both_intentions_and_external_deeds_as_objects_of_public_notice:
  fixes act thought disclosed :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> d. act d \<or> thought d \<longrightarrow> disclosed d"
    "\<forall> p d. disclosed d \<longrightarrow> knows p d"
  shows "\<forall> p d. act d \<or> thought d \<longrightarrow> knows p d"
  using assms by auto

lemma publicly_known_pardoned_deeds_defeat_secrecy_as_an_automatic_effect_of_pardon:
  fixes david :: "'kind"
    and forgiven publicKnown :: "'kind \<Rightarrow> bool"
  assumes "forgiven david \<and> publicKnown david"
    "\<forall> x y. forgiven x \<longrightarrow> forgiven y \<longrightarrow> publicKnown x \<longrightarrow> publicKnown y"
  shows "(\<forall> y. forgiven y \<longrightarrow> publicKnown y) \<and> \<not> (\<forall> y. forgiven y \<longrightarrow> \<not> publicKnown y)"
  using assms(1) assms(2)[rule_format, of david] by blast

lemma the_public_manifestation_of_a_sentences_justice_requires_evidence_for_every_relevant_observer_under_the_authors_rule:
  fixes sentenceKnown seesJustice :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and basis :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> viewer subject. sentenceKnown viewer subject"
    "\<forall> v p. sentenceKnown v p \<longrightarrow> seesJustice v p"
    "\<forall> v p d. seesJustice v p \<longrightarrow> basis p d \<longrightarrow> knows v d"
  shows "\<forall> v p d. basis p d \<longrightarrow> knows v d"
  using assms by auto

lemma the_master_allows_concealment_from_others_consistently_with_personal_recollection_after_pardon:
  fixes owner other :: "'person"
    and deed :: "'kind"
    and recalls publiclyKnows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and pardoned :: "'kind \<Rightarrow> bool"
  assumes "recalls owner deed"
    "pardoned deed"
    "\<not> publiclyKnows other deed"
  shows "(\<exists> d. pardoned d \<and> recalls owner d) \<and> \<not> (\<forall> p d. recalls p d \<longrightarrow> (\<forall> q. publiclyKnows q d))"
  using recall_of_ones_own_pardoned_deeds_does_not_by_itself_entail_disclosure_of_each_such_deed_to_every_other_person[where owner=owner and other=other and deed=deed and recalls=recalls and publiclyKnows=publiclyKnows and pardoned=pardoned] assms by blast

lemma hiding_a_pardoned_deed_can_also_hide_the_full_object_of_a_publicly_praised_act_of_penance:
  fixes deed penance :: "'kind"
    and objectOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and fullyKnown known :: "'kind \<Rightarrow> bool"
  assumes "objectOf penance deed"
    "\<forall> a d. fullyKnown a \<longrightarrow> objectOf a d \<longrightarrow> known d"
    "\<not> known deed"
  shows "\<not> fullyKnown penance"
  using assms by auto

lemma an_aggregate_mark_of_glory_cannot_of_itself_identify_each_deed_when_two_histories_have_the_same_total:
  fixes first second :: "'kind"
    and total :: "'kind \<Rightarrow> nat"
  assumes "first \<noteq> second"
    "total first = total second"
  shows "\<not> (\<exists> recover. recover (total first) = first \<and> recover (total second) = second)"
  using assms by metis

lemma natural_inability_to_see_a_deed_in_itself_leaves_its_effects_and_divine_disclosure_available:
  fixes deed :: "'kind"
    and effect divine naturalDirect known :: "'kind \<Rightarrow> bool"
  assumes "effect deed \<or> divine deed"
    "\<forall> d. effect d \<longrightarrow> known d"
    "\<forall> d. divine d \<longrightarrow> known d"
    "\<not> naturalDirect deed"
  shows "known deed \<and> \<not> naturalDirect deed"
  using assms by auto

lemma public_remembrance_can_honour_penance_without_shaming_a_person_free_of_fear_of_disgrace:
  fixes saint :: "'person"
    and commemorated fearsDisgrace ashamed penanceHonoured :: "'person \<Rightarrow> bool"
  assumes "commemorated saint \<and> penanceHonoured saint"
    "\<not> fearsDisgrace saint"
    "\<forall> p. ashamed p \<longrightarrow> fearsDisgrace p"
  shows "commemorated saint \<and> penanceHonoured saint \<and> \<not> ashamed saint"
  using assms by auto

lemma a_judgment_that_tracks_the_deed_remains_fixed_when_the_number_of_similar_offenders_changes:
  fixes few many gravity :: "nat"
    and assessment :: "nat \<Rightarrow> nat"
  assumes "few < many"
    "\<forall> n. assessment n = gravity"
  shows "few \<noteq> many \<and> assessment few = assessment many"
  using assms by auto

lemma successive_lamentation_precludes_a_single_instant_only_if_the_acts_of_attention_themselves_are_distinct_in_time:
  fixes first second :: "nat"
    and timeOf :: "nat \<Rightarrow> nat"
  assumes "timeOf first < timeOf second"
  shows "\<not> (\<exists> t. timeOf first = t \<and> timeOf second = t)"
  using assms by auto

lemma a_limit_of_one_object_per_intellectual_act_prohibits_seeing_distinct_deeds_in_that_act:
  fixes first second :: "'kind"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> a x y. sees a x \<longrightarrow> sees a y \<longrightarrow> x = y"
  shows "\<not> (\<exists> a. sees a first \<and> sees a second)"
  using assms(1) assms(2)[rule_format, where x=first and y=second] by blast

lemma a_natural_limit_of_angelic_cognition_transfers_only_under_a_bound_on_the_same_kind_of_human_cognition:
  fixes human angelic :: "nat"
    and eachActHas :: "nat"
  assumes "human \<le> angelic"
    "angelic < eachActHas"
  shows "human < eachActHas"
  using assms by arith

lemma a_single_sudden_appearance_can_be_a_common_time_for_all_the_deeds_brought_to_mind_with_it:
  fixes appearance :: "nat"
    and evil :: "'kind \<Rightarrow> bool"
    and beforeMind :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> d. evil d \<longrightarrow> beforeMind d appearance"
  shows "\<exists> t. \<forall> d. evil d \<longrightarrow> beforeMind d t"
  using assms by auto

lemma a_positive_uniform_reading_time_would_bound_the_number_of_entries_that_can_be_read_before_a_deadline:
  fixes entries lower deadline totalTime :: "nat"
  assumes "totalTime \<le> deadline"
    "entries * lower \<le> totalTime"
    "deadline < entries * lower"
  shows "False"
  using assms by arith

lemma seeing_several_deeds_in_the_word_can_unite_them_in_one_intellectual_act:
  fixes word :: "'person"
    and first second :: "'kind"
    and inWord :: "'kind \<Rightarrow> bool"
    and through :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and actOf :: "'person \<Rightarrow> nat"
    and seenInAct :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "inWord first \<and> inWord second"
    "\<forall> d. inWord d \<longrightarrow> through d word"
    "\<forall> d f. through d f \<longrightarrow> seenInAct d (actOf f)"
  shows "\<exists> a. seenInAct first a \<and> seenInAct second a"
  using one_form_can_unite_several_objects_in_an_act[where word=word and inWord=inWord and through=through and actOf=actOf and seenInAct=seenInAct] assms by blast

lemma merely_knowing_a_general_kind_does_not_enumerate_the_individual_deeds_under_it:
  fixes first second :: "'kind"
    and category :: "'kind \<Rightarrow> nat"
  assumes "first \<noteq> second"
    "category first = category second"
  shows "\<not> (\<exists> recover. recover (category first) = first \<and> recover (category second) = second)"
  using an_aggregate_mark_of_glory_cannot_of_itself_identify_each_deed_when_two_histories_have_the_same_total[where first=first and second=second and total=category] assms by blast

primrec time_of_consideration :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "time_of_consideration bound 0 = bound / 2"
| "time_of_consideration bound (Suc n) = (time_of_consideration bound n + bound) / 2"

lemma any_positive_time_window_contains_ordered_distinct_instants_for_an_arbitrary_finite_list_of_deeds:
  fixes bound :: "real"
  assumes "0 < bound"
  shows "(\<forall> n. 0 < time_of_consideration bound n \<and> time_of_consideration bound n < bound) \<and> (\<forall> i j. i < j \<longrightarrow> time_of_consideration bound i < time_of_consideration bound j)"
  proof -
  have inside: "0 < time_of_consideration bound n \<and> time_of_consideration bound n < bound" for n
    using assms by (induction n, auto)
  have step: "time_of_consideration bound n < time_of_consideration bound (Suc n)" for n
    using inside[of n] by simp
  have mono: "strict_mono (time_of_consideration bound)" using step by (simp add: strict_mono_Suc_iff)
  show ?thesis using inside mono by (auto dest: strict_monoD)
qed

lemma the_middle_account_allows_individual_attention_in_order_with_no_lower_bound_on_the_length_of_the_encounter:
  fixes bound :: "real"
    and i j :: "nat"
  assumes "0 < bound"
    "i < j"
  shows "0 < time_of_consideration bound i \<and> time_of_consideration bound i < time_of_consideration bound j \<and> time_of_consideration bound j < bound"
  using any_positive_time_window_contains_ordered_distinct_instants_for_an_arbitrary_finite_list_of_deeds[of bound] assms by blast

end
