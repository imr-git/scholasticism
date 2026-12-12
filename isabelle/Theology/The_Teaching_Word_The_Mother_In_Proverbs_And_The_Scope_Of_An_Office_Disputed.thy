theory The_Teaching_Word_The_Mother_In_Proverbs_And_The_Scope_Of_An_Office_Disputed
  imports Speech_And_Instruction Lombard_Wisdom_And_Connected_Virtues_Arguments The_Speaker_The_Hearer_And_The_Range_Of_A_Community_Disputed
begin

datatype proverb_parent = MotherPr | FatherPr
datatype proverb_reading = AquinasPr | GreekPr | HebrewPr
fun names_teacher :: "proverb_reading \<Rightarrow> proverb_parent \<Rightarrow> bool" where
 "names_teacher AquinasPr MotherPr=True" | "names_teacher AquinasPr FatherPr=False"
 | "names_teacher GreekPr p=True" | "names_teacher HebrewPr MotherPr=False" | "names_teacher HebrewPr FatherPr=True"

lemma attaining_an_intelligible_utterance_by_rhetorical_art_does_not_secure_all_three_ends_of_teaching:
  fixes intelligible moves fulfills :: "'e \<Rightarrow> bool"
    and speech :: "'e"
  assumes "intelligible speech"
    "\<not> moves speech"
    "\<forall> e. fulfills e \<longrightarrow> moves e"
  shows "\<exists> e. intelligible e \<and> \<not> fulfills e"
  by (rule speaking_a_common_language_does_not_exhaust_the_gift_of_teaching[where intelligible=intelligible and movesToAct=moves and fulfillsEveryAim=fulfills and speech=speech, OF assms])

lemma pauls_exclusion_of_boastful_eloquence_does_not_extend_to_every_spoken_act_of_teaching:
  fixes eloquence preaching hasPower :: "'e \<Rightarrow> bool"
    and boast instruction :: "'e"
  assumes "eloquence boast \<and> \<not> hasPower boast"
    "preaching instruction \<and> hasPower instruction"
  shows "instruction \<noteq> boast \<and> \<not> (\<forall> e. preaching e \<longrightarrow> \<not> hasPower e)"
  using assms by metis

lemma the_removal_of_an_obstacle_does_not_establish_that_its_removal_earns_the_gift:
  fixes clear received earned :: "'e \<Rightarrow> bool"
    and withholding grant :: "'e"
  assumes "clear withholding \<and> \<not> received withholding"
    "clear grant \<and> received grant"
    "\<forall> e. earned e \<longrightarrow> received e"
  shows "(\<exists> e. clear e \<and> received e) \<and> \<not> (\<forall> e. clear e \<longrightarrow> earned e)"
  using assms by blast

lemma possessing_the_faith_to_be_expressed_does_not_give_every_believer_the_special_competence_to_explain_and_defend_it:
  fixes believer :: "'p"
    and faithful discerns teaching instruct defend :: "'p \<Rightarrow> bool"
  assumes "faithful believer"
    "discerns believer"
    "\<not> teaching believer"
    "\<forall> p. teaching p \<longleftrightarrow> instruct p \<and> defend p"
  shows "(faithful believer \<and> discerns believer \<and> \<not> (instruct believer \<and> defend believer)) \<and> \<not> (\<forall> p. faithful p \<and> discerns p \<longrightarrow> teaching p)"
  by (rule a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense[where believer=believer and strongFaith=faithful and discerns=discerns and teachingScience=teaching and canInstruct=instruct and canDefend=defend, OF assms])

lemma sirachs_gracious_tongue_supplies_a_case_in_which_goodness_of_speech_serves_friendship:
  fixes good gracious sustained :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "good speaker \<and> gracious speaker"
    "\<forall> p. good p \<longrightarrow> sustained p"
  shows "\<exists> p. gracious p \<and> sustained p"
  using assms by blast

lemma what_eloquence_can_achieve_in_one_respect_can_be_taken_up_under_a_higher_cause:
  fixes intelligible moves fulfills :: "'e \<Rightarrow> bool"
    and speech :: "'e"
  assumes "intelligible speech"
    "\<not> moves speech"
    "\<forall> e. fulfills e \<longrightarrow> moves e"
  shows "\<exists> e. intelligible e \<and> \<not> fulfills e"
  by (rule attaining_an_intelligible_utterance_by_rhetorical_art_does_not_secure_all_three_ends_of_teaching[where intelligible=intelligible and moves=moves and fulfills=fulfills and speech=speech, OF assms])

lemma the_qualification_about_human_eloquence_interprets_pauls_contrast_between_words_and_power:
  fixes eloquence preaching hasPower :: "'e \<Rightarrow> bool"
    and boast instruction :: "'e"
  assumes "eloquence boast \<and> \<not> hasPower boast"
    "preaching instruction \<and> hasPower instruction"
  shows "instruction \<noteq> boast \<and> \<not> (\<forall> e. preaching e \<longrightarrow> \<not> hasPower e)"
  by (rule pauls_exclusion_of_boastful_eloquence_does_not_extend_to_every_spoken_act_of_teaching[where eloquence=eloquence and preaching=preaching and hasPower=hasPower and boast=boast and instruction=instruction, OF assms])

lemma removing_an_impediment_to_a_gift_differs_from_directly_meriting_its_conferral:
  fixes clear received earned :: "'e \<Rightarrow> bool"
    and withholding grant :: "'e"
  assumes "clear withholding \<and> \<not> received withholding"
    "clear grant \<and> received grant"
    "\<forall> e. earned e \<longrightarrow> received e"
  shows "(\<exists> e. clear e \<and> received e) \<and> \<not> (\<forall> e. clear e \<longrightarrow> earned e)"
  by (rule the_removal_of_an_obstacle_does_not_establish_that_its_removal_earns_the_gift[where clear=clear and received=received and earned=earned and withholding=withholding and grant=grant, OF assms])

lemma augustines_science_of_serving_faith_can_explain_why_no_third_kind_of_teaching_gift_is_named:
  fixes believer :: "'p"
    and faithful discerns teaching instruct defend :: "'p \<Rightarrow> bool"
  assumes "faithful believer"
    "discerns believer"
    "\<not> teaching believer"
    "\<forall> p. teaching p \<longleftrightarrow> instruct p \<and> defend p"
  shows "(faithful believer \<and> discerns believer \<and> \<not> (instruct believer \<and> defend believer)) \<and> \<not> (\<forall> p. faithful p \<and> discerns p \<longrightarrow> teaching p)"
  by (rule possessing_the_faith_to_be_expressed_does_not_give_every_believer_the_special_competence_to_explain_and_defend_it[where believer=believer and faithful=faithful and discerns=discerns and teaching=teaching and instruct=instruct and defend=defend, OF assms])

lemma the_readings_of_proverbs_agree_that_a_parent_teaches_but_differ_on_the_grammatical_witness_for_the_mother:
 "(\<forall>r. \<exists>p. names_teacher r p) \<and> names_teacher AquinasPr MotherPr \<and> names_teacher GreekPr MotherPr \<and> \<not> names_teacher HebrewPr MotherPr"
 proof (intro conjI)
  show "\<forall>r. \<exists>p. names_teacher r p"
  proof
   fix r show "\<exists>p. names_teacher r p"
    by (cases r; metis names_teacher.simps)
  qed
 qed simp_all

lemma a_prophetic_gift_attributed_to_a_woman_does_not_by_itself_identify_the_office_of_public_teacher:
  fixes hasProphecy speaksByOffice :: "'p \<Rightarrow> bool"
    and prophetess :: "'p"
  assumes "hasProphecy prophetess"
    "\<not> speaksByOffice prophetess"
  shows "\<not> (\<forall> p. hasProphecy p \<longrightarrow> speaksByOffice p)"
  using assms by blast

lemma a_family_teachers_means_of_serving_others_can_satisfy_a_general_charge_to_share_a_gift:
  fixes instructs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and benefits household :: "'a \<Rightarrow> bool"
    and teacher :: "'p"
    and lesson :: "'a"
  assumes "instructs teacher lesson \<and> household lesson"
    "\<forall> p a. instructs p a \<longrightarrow> household a \<longrightarrow> benefits a"
  shows "\<exists> a. instructs teacher a \<and> household a \<and> benefits a"
  using assms by blast

lemma the_two_pauline_texts_about_public_assemblies_do_not_remove_the_private_teaching_aquinas_concedes:
  fixes hasGift commissioned mayAddress :: "'p \<Rightarrow> bool"
    and teacher :: "'p"
  assumes "hasGift teacher"
    "\<not> commissioned teacher"
    "\<forall> p. mayAddress p \<longrightarrow> commissioned p"
  shows "\<exists> p. hasGift p \<and> \<not> mayAddress p"
  by (rule a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction[where privateTeachingGift=hasGift and authorizedPublicly=commissioned and mayTeachAssembly=mayAddress and womanTeacher=teacher, OF assms])

lemma the_maternal_reading_contributes_a_private_teacher_while_the_hebrew_reading_alone_does_not_name_her:
 "names_teacher AquinasPr MotherPr \<and> names_teacher GreekPr MotherPr \<and> \<not> names_teacher HebrewPr MotherPr"
 by (rule conjunct2[OF the_readings_of_proverbs_agree_that_a_parent_teaches_but_differ_on_the_grammatical_witness_for_the_mother])

lemma the_illumination_attested_for_the_prophetesses_is_distinct_from_the_rule_aquinas_applies_to_a_public_office:
  fixes hasProphecy speaksByOffice :: "'p \<Rightarrow> bool"
    and prophetess :: "'p"
  assumes "hasProphecy prophetess"
    "\<not> speaksByOffice prophetess"
  shows "\<not> (\<forall> p. hasProphecy p \<longrightarrow> speaksByOffice p)"
  by (rule a_prophetic_gift_attributed_to_a_woman_does_not_by_itself_identify_the_office_of_public_teacher[where hasProphecy=hasProphecy and speaksByOffice=speaksByOffice and prophetess=prophetess, OF assms])

lemma a_private_lesson_can_put_a_gift_for_wisdom_or_knowledge_at_the_service_of_another:
  fixes instructs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and benefits household :: "'a \<Rightarrow> bool"
    and teacher :: "'p"
    and lesson :: "'a"
  assumes "instructs teacher lesson \<and> household lesson"
    "\<forall> p a. instructs p a \<longrightarrow> household a \<longrightarrow> benefits a"
  shows "\<exists> a. instructs teacher a \<and> household a \<and> benefits a"
  by (rule a_family_teachers_means_of_serving_others_can_satisfy_a_general_charge_to_share_a_gift[where instructs=instructs and benefits=benefits and household=household and teacher=teacher and lesson=lesson, OF assms])

end
