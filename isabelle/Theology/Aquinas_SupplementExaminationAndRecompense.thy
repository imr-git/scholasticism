theory Aquinas_SupplementExaminationAndRecompense
  imports Aquinas_SupplementMinisterAndWitness
begin

lemma johns_exclusion_of_judgment_for_believers_extends_to_the_good_under_the_objections_unrestricted_reading:
  fixes good believes judged :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. good p \<longrightarrow> believes p"
    "\<forall> p. believes p \<longrightarrow> \<not> judged p"
  shows "\<forall> p. good p \<longrightarrow> \<not> judged p"
  using assms by auto

lemma certainty_of_beatitude_excludes_a_hearing_only_if_inquiry_has_no_public_purpose:
  fixes saint :: "'person"
    and blessed certain examined :: "'person \<Rightarrow> bool"
  assumes "blessed saint"
    "\<forall> p. blessed p \<longrightarrow> certain p"
    "\<forall> p. certain p \<longrightarrow> \<not> examined p"
  shows "\<not> examined saint"
  using assms by auto

lemma fearlessness_of_the_blessed_excludes_examination_only_if_it_necessarily_frightens_everyone_under_examination:
  fixes saint :: "'person"
    and blessed fears examined :: "'person \<Rightarrow> bool"
  assumes "blessed saint"
    "\<forall> p. blessed p \<longrightarrow> \<not> fears p"
    "\<forall> p. examined p \<longrightarrow> fears p"
  shows "\<not> examined saint"
  using assms by auto

lemma pauls_universal_recompense_includes_the_good_without_settling_the_scope_of_examination:
  fixes saint :: "'person"
    and good receives judgedForAward :: "'person \<Rightarrow> bool"
  assumes "good saint"
    "\<forall> p. receives p"
    "\<forall> p. receives p \<longrightarrow> judgedForAward p"
  shows "\<exists> p. good p \<and> judgedForAward p"
  using assms by auto

lemma a_universal_judgment_includes_each_person_under_the_respect_in_which_it_is_universal:
  fixes inScope receives :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. inScope p"
    "\<forall> p. inScope p \<longrightarrow> receives p"
  shows "\<forall> p. receives p"
  using assms by auto

lemma two_people_can_both_receive_a_favorable_award_while_only_the_mixed_case_requires_examination:
  fixes dedicated mixedPerson :: "'person"
    and good mixture examined receives :: "'person \<Rightarrow> bool"
  assumes "good dedicated \<and> good mixedPerson"
    "\<not> mixture dedicated \<and> mixture mixedPerson"
    "\<forall> p. good p \<longrightarrow> receives p"
    "\<forall> p. examined p \<longleftrightarrow> mixture p"
  shows "(receives dedicated \<and> \<not> examined dedicated) \<and> (receives mixedPerson \<and> examined mixedPerson)"
  using assms by blast

lemma a_use_of_judgment_for_condemnation_does_not_exclude_the_believers_favorable_recompense:
  fixes believer :: "'person"
    and condemned awarded :: "'person \<Rightarrow> bool"
  assumes "\<not> condemned believer"
    "awarded believer"
  shows "\<not> (\<forall> p. awarded p \<longrightarrow> condemned p)"
  using assms by auto

lemma a_favorable_result_already_certain_to_its_subject_can_gain_publicly_known_grounds:
  fixes viewer subject :: "'person"
    and ground :: "'kind"
    and ownCertain :: "'person \<Rightarrow> bool"
    and hears seesJustice :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and basis knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ownCertain subject"
    "\<forall> p q. hears p q"
    "\<forall> p q. hears p q \<longrightarrow> seesJustice p q"
    "\<forall> p q d. seesJustice p q \<longrightarrow> basis q d \<longrightarrow> knows p d"
    "basis subject ground"
  shows "ownCertain subject \<and> knows viewer ground"
  using the_public_manifestation_of_a_sentences_justice_requires_evidence_for_every_relevant_observer_under_the_authors_rule[where sentenceKnown=hears and seesJustice=seesJustice and basis=basis and knows=knows] assms by blast

lemma gregorys_fear_can_belong_to_the_mortal_preliminary_stage_and_be_absent_in_the_final_state:
  fixes before last :: "'kind"
    and fear :: "'kind \<Rightarrow> bool"
  assumes "fear before"
    "\<not> fear last"
  shows "before \<noteq> last \<and> \<not> (\<forall> t. fear t)"
  using assms by auto

lemma similar_certainty_of_an_unfavorable_result_would_imply_identical_examination_only_if_certainty_determined_the_procedure:
  fixes unbeliever believer :: "'person"
    and certain examined :: "'person \<Rightarrow> bool"
  assumes "certain unbeliever \<and> certain believer"
    "\<not> examined unbeliever"
    "\<forall> p q. certain p \<longrightarrow> certain q \<longrightarrow> (examined p \<longleftrightarrow> examined q)"
  shows "\<not> examined believer"
  using assms(1,2) assms(3)[rule_format, of unbeliever believer] by blast

lemma absence_of_a_terrifying_address_would_confer_a_relative_benefit_only_if_all_its_contents_were_exclusively_distressing:
  fixes address solelyHarsh relativeBenefit :: "bool"
  assumes "address"
    "address \<longrightarrow> solelyHarsh"
    "solelyHarsh \<longrightarrow> relativeBenefit"
    "\<not> relativeBenefit"
  shows "False"
  using assms by auto

lemma a_penalty_determined_according_to_fault_requires_an_awarding_judgment_under_the_contrarys_principle:
  fixes culpable measured judgedForAward :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. culpable p \<longrightarrow> measured p"
    "\<forall> p. measured p \<longrightarrow> judgedForAward p"
  shows "\<forall> p. culpable p \<longrightarrow> judgedForAward p"
  using assms by auto

lemma the_same_unfavorable_recompense_can_follow_two_different_procedures_under_the_authors_account_of_faith:
  fixes faithful other :: "'person"
    and adverse foundation examined :: "'person \<Rightarrow> bool"
  assumes "adverse faithful \<and> adverse other"
    "foundation faithful \<and> \<not> foundation other"
    "\<forall> p. adverse p \<longrightarrow> (examined p \<longleftrightarrow> foundation p)"
  shows "(adverse faithful \<and> examined faithful) \<and> (adverse other \<and> \<not> examined other)"
  using assms by blast

lemma the_supplements_two_distinctions_give_the_four_congregations_reported_by_lombard:
  fixes examined reigns :: "bool"
  shows "\<exists>!order. hearing_and_outcome order = (examined,reigns)"
  using each_combination_of_restricted_examination_and_destiny_has_its_own_order[of examined reigns] by blast

lemma known_condemnation_need_not_remove_a_public_reason_for_reviewing_an_outward_citizens_case:
  fixes citizen :: "'person"
    and outward admitted groundsVisible :: "'person \<Rightarrow> bool"
  assumes "outward citizen \<and> \<not> admitted citizen"
    "\<forall> p. outward p \<longrightarrow> \<not> admitted p \<longrightarrow> groundsVisible p"
  shows "groundsVisible citizen \<and> \<not> (\<forall> p. outward p \<longrightarrow> admitted p)"
  using assms by auto

lemma a_common_terrible_sentence_can_be_distinguished_from_the_content_of_a_particular_address:
  fixes faithful other :: "'person"
    and adverse terrible addressed :: "'person \<Rightarrow> bool"
  assumes "adverse faithful \<and> adverse other"
    "\<forall> p. adverse p \<longrightarrow> terrible p"
    "addressed faithful \<and> \<not> addressed other"
  shows "terrible faithful \<and> terrible other \<and> \<not> (\<forall> p. terrible p \<longrightarrow> addressed p)"
  using assms by auto

lemma pauls_reference_to_judging_angels_points_to_the_future_under_an_exhaustive_temporal_division:
  fixes present future :: "bool"
  assumes "present \<or> future"
    "\<not> present"
  shows "future"
  using assms by auto

lemma a_reserved_time_of_public_confinement_would_be_a_new_examination_only_under_the_objections_identification:
  fixes futureFall earlierFear newExamination :: "bool"
  assumes "futureFall \<and> earlierFear"
    "futureFall \<longrightarrow> earlierFear \<longrightarrow> newExamination"
  shows "newExamination"
  using assms by auto

lemma being_reserved_for_a_future_judgment_implies_a_new_hearing_only_if_the_term_is_read_in_that_sense:
  fixes fallen :: "'person"
    and reserved futureAction reviewed :: "'person \<Rightarrow> bool"
  assumes "reserved fallen"
    "\<forall> p. reserved p \<longrightarrow> futureAction p"
    "\<forall> p. futureAction p \<longrightarrow> reviewed p"
  shows "reviewed fallen"
  using assms by auto

lemma a_prior_definitive_sentence_excludes_a_second_original_sentence_on_the_same_matter:
  fixes original later :: "'kind"
    and matter :: "'kind \<Rightarrow> nat"
    and settled :: "'kind \<Rightarrow> bool"
  assumes "settled original"
    "original \<noteq> later"
    "matter original = matter later"
    "\<forall> x y. settled x \<longrightarrow> settled y \<longrightarrow> matter x = matter y \<longrightarrow> x = y"
  shows "\<not> settled later"
  using assms(1,2,3) assms(4)[rule_format, of original later] by blast

lemma a_lack_of_mixed_judicially_relevant_merit_precludes_examination_under_the_authors_criterion:
  fixes angel :: "'person"
    and mixed examined :: "'person \<Rightarrow> bool"
  assumes "\<not> mixed angel"
    "\<forall> p. examined p \<longrightarrow> mixed p"
  shows "\<not> examined angel"
  using assms by auto

lemma fixed_original_recompense_and_a_later_response_to_the_fruits_of_ministry_have_distinct_arguments:
  fixes first last :: "'kind"
    and original fruit additional :: "'kind \<Rightarrow> nat"
  assumes "original first = original last"
    "fruit first < fruit last"
    "\<forall> a b. fruit a < fruit b \<longrightarrow> additional a < additional b"
  shows "original first = original last \<and> additional first < additional last \<and> \<not> (\<forall> a b. original a = original b \<longrightarrow> additional a = additional b)"
  using assms(1,2) assms(3)[rule_format, of first last] by (metis less_irrefl)

lemma a_human_superior_in_some_respect_can_judge_an_angel_by_comparison_without_holding_judicial_authority_over_it:
  fixes human angel :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and compares :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "rank angel < rank human"
    "\<forall> p q. rank q < rank p \<longrightarrow> compares p q"
  shows "compares human angel \<and> human \<noteq> angel"
  using assms(1) assms(2)[rule_format, where p=human and q=angel] by auto

lemma ending_an_interim_permission_to_go_out_can_realize_a_public_confinement_without_another_verdict:
  fixes interim last :: "'kind"
    and probation permission settled :: "'kind \<Rightarrow> bool"
  assumes "permission interim"
    "\<not> probation last \<and> settled last"
    "\<forall> t. permission t \<longrightarrow> probation t"
  shows "permission interim \<and> \<not> permission last \<and> settled last"
  using assms by auto

lemma the_same_end_of_permission_gives_a_future_execution_to_which_peters_reservation_can_refer:
  fixes interim last :: "'kind"
    and probation permission settled :: "'kind \<Rightarrow> bool"
  assumes "permission interim"
    "\<not> probation last \<and> settled last"
    "\<forall> t. permission t \<longrightarrow> probation t"
  shows "interim \<noteq> last \<and> settled last"
  using ending_an_interim_permission_to_go_out_can_realize_a_public_confinement_without_another_verdict[where interim=interim and last=last and probation=probation and permission=permission and settled=settled] assms by blast

end
