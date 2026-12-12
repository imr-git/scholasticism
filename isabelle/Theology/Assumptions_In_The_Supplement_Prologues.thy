theory Assumptions_In_The_Supplement_Prologues
  imports Aquinas_SupplementKeys Aquinas_SupplementMarriage Aquinas_SupplementBond Aquinas_SupplementResurrection Petition_And_Prayer Moral_Attainment
begin

lemma annexing_an_act_to_the_keys_keeps_its_ministerial_exercise_under_the_principal_power:
  fixes christ minister :: "'agent"
    and obstacle :: "'obstacle"
    and act :: "'act"
    and empowers :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and ministerial principal :: "'agent \<Rightarrow> 'obstacle \<Rightarrow> bool"
    and annexed eligible :: "'act \<Rightarrow> bool"
    and mayExercise :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
  assumes passion: "principal christ obstacle"
    and office: "empowers christ minister"
    and application: "(\<forall> x y f. principal x f \<longrightarrow> empowers x y \<longrightarrow> ministerial y f)"
    and connection: "annexed act"
    and limits: "(\<forall> x a. mayExercise x a \<longrightarrow> eligible a)"
    and outside: "\<not> eligible act"
  shows "ministerial minister obstacle \<and> annexed act \<and> \<not> mayExercise minister act"
proof -
  have key: "ministerial minister obstacle" by (rule the_ministerial_key_depends_on_christs_principal_causality[OF passion office application])
  with assms show ?thesis by blast
qed

lemma a_pledge_can_precede_the_mutual_consent_that_the_compiler_names_as_cause:
  fixes pledge :: "'pair"
    and promised union contract consents :: "'pair \<Rightarrow> bool"
  assumes engaged: "promised pledge"
    and futureOnly: "\<not> consents pledge"
    and sign: "(\<forall> x. union x \<longrightarrow> contract x)"
    and consentRule: "(\<forall> x. contract x \<longrightarrow> consents x)"
  shows "(promised pledge \<and> \<not> union pledge) \<and> \<not> ((\<forall> x. promised x \<longrightarrow> union x))"
proof -
  have necessary: "union pledge \<longrightarrow> consents pledge" using the_contractual_sign_requires_mutual_consent[where union=pledge and sacramentalUnion=union and contractualUnion=contract and mutuallyConsented=consents] sign consentRule by blast
  with assms show ?thesis by blast
qed

lemma disparity_at_contract_and_unbelief_in_an_existing_natural_union_have_different_scope:
  fixes pair :: "'couple"
    and office marriage perfection barredAtContract :: "'couple \<Rightarrow> bool"
  assumes natural: "office pair"
    and enough: "(\<forall> x. office x \<longrightarrow> marriage x)"
    and lacks: "\<not> perfection pair"
    and bars: "(\<forall> x. barredAtContract x \<longrightarrow> \<not> marriage x)"
  shows "(marriage pair \<and> \<not> perfection pair) \<and> \<not> ((\<forall> x. \<not> perfection x \<longrightarrow> barredAtContract x))"
proof -
  have h: "marriage pair \<and> \<not> perfection pair" by (rule natural_marriage_can_be_recognized_without_the_final_sacramental_perfection[where union=pair and naturalOffice=office and marriage=marriage and finalPerfection=perfection, OF natural enough lacks])
  with assms show ?thesis by blast
qed

lemma the_impediment_to_marital_cohabitation_can_leave_the_exclusive_bond_in_force:
  fixes pair :: "'couple"
    and separated bond free acts :: "'couple \<Rightarrow> bool"
  assumes apart: "separated pair"
    and remains: "bond pair"
    and exclusive: "(\<forall> x. bond x \<longrightarrow> \<not> free x)"
    and suspends: "(\<forall> x. separated x \<longrightarrow> \<not> acts x)"
  shows "(bond pair \<and> \<not> acts pair) \<and> (separated pair \<and> \<not> free pair)"
proof -
  have h: "separated pair \<and> \<not> free pair" by (rule continuing_marriage_excludes_a_new_union_despite_separation[where pair=pair and separated=separated and livingBond=bond and freeForNewUnion=free, OF apart remains exclusive])
  with assms show ?thesis by blast
qed

lemma remission_of_fault_and_release_from_bodily_death_answer_different_defects:
  fixes penitent :: "'person"
    and freedFromGuilt mortal risen :: "'person \<Rightarrow> bool"
  assumes remitted: "freedFromGuilt penitent"
    and stillMortal: "mortal penitent"
    and resurrection: "(\<forall> x. risen x \<longrightarrow> \<not> mortal x)"
  shows "(freedFromGuilt penitent \<and> \<not> risen penitent) \<and> \<not> ((\<forall> x. freedFromGuilt x \<longrightarrow> risen x))"
using assms by blast

lemma the_prior_proof_of_intercession_leaves_knowledge_of_a_particular_petition_to_be_explained:
  fixes saint pilgrim :: "'person"
    and love canBenefit :: "'person \<Rightarrow> bool"
    and willsGood intercedes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and request :: "'petition"
    and naturallyKnown :: "'petition \<Rightarrow> 'person \<Rightarrow> bool"
  assumes charity: "love saint"
    and helped: "canBenefit pilgrim"
    and willing: "(\<forall> x y. love x \<longrightarrow> canBenefit y \<longrightarrow> willsGood x y)"
    and expresses: "(\<forall> x y. willsGood x y \<longrightarrow> canBenefit y \<longrightarrow> intercedes x y)"
    and hiddenPetition: "\<not> naturallyKnown request saint"
  shows "intercedes saint pilgrim \<and> \<not> ((\<forall> x y q. intercedes x y \<longrightarrow> naturallyKnown q x))"
proof -
  have h: "intercedes saint pilgrim" by (rule perfected_charity_can_ground_intercession_for_the_living[where saint=saint and pilgrim=pilgrim and perfectlyLoves=love and canBenefit=canBenefit and willsGoodFor=willsGood and intercedesFor=intercedes, OF charity helped willing expresses])
  with hiddenPetition show ?thesis by blast
qed

lemma personal_identity_at_resurrection_is_common_without_equating_the_conditions_of_the_risen:
  fixes first second :: "'risen"
    and identical blessed originalPositions :: "'risen \<Rightarrow> bool"
  assumes both: "identical first \<and> identical second"
    and glory: "blessed first"
    and different: "\<not> blessed second"
    and rearranged: "\<not> originalPositions second"
  shows "(identical first \<and> identical second) \<and> \<not> ((\<forall> x. identical x \<longrightarrow> blessed x)) \<and> \<not> ((\<forall> x. identical x \<longrightarrow> originalPositions x))"
proof -
  have changed: "\<not> (\<forall>x. identical x \<longrightarrow> originalPositions x)"
    by (rule personal_identity_and_the_actual_arrangement_of_parts_are_distinct_questions[where rearranged=second and samePerson=identical and sameAccidentalArrangement=originalPositions]; use both rearranged in blast)
  with assms show ?thesis by blast
qed

lemma the_principal_perfection_of_beatitude_has_priority_over_its_special_adornments:
  fixes first second :: "'person"
    and knows sees seeks satisfied crowned :: "'person \<Rightarrow> bool"
  assumes known: "knows first \<and> knows second"
    and wonder: "(\<forall> x. knows x \<longrightarrow> \<not> sees x \<longrightarrow> seeks x)"
    and rest: "(\<forall> x. satisfied x \<longrightarrow> \<not> seeks x)"
    and complete: "satisfied first \<and> satisfied second"
    and distinction: "crowned first \<and> \<not> crowned second"
  shows "(sees first \<and> sees second) \<and> \<not> ((\<forall> x. sees x \<longrightarrow> crowned x))"
proof -
  have both: "sees first \<and> sees second"
    by (intro conjI; rule first_cause_must_be_known_in_essence[where knowsCause=knows and seeksEssence=seeks and satisfied=satisfied]; use assms in blast)
  with distinction show ?thesis by blast
qed

end
