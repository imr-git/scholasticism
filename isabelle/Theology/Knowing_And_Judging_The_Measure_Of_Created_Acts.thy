theory Knowing_And_Judging_The_Measure_Of_Created_Acts
  imports The_Citizens_Education_And_The_Acts_Of_The_Lawgiver The_Eternal_Measure_The_Written_Heart_And_The_Two_Covenants Written_Law_Equity_And_Public_Jurisdiction_Disputed Aquinas_SocratesSittingAndTheTwoWaysAJudgmentChanges Created_Necessity_Natural_Agency_And_Willing_Obedience
begin

lemma augustines_square_forum_and_small_square_gem_can_be_judged_by_one_unchanging_rule_though_the_judging_mind_can_err:
  fixes mind standard :: "'k"
    and forum gem :: "'o"
    and varies :: "'k \<Rightarrow> bool"
    and size :: "'o \<Rightarrow> nat"
    and judgesBy :: "'o \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "varies mind"
    "\<not> varies standard"
    "size forum \<noteq> size gem"
    "judgesBy forum standard \<and> judgesBy gem standard"
  shows "(standard \<noteq> mind \<and> judgesBy forum standard \<and> judgesBy gem standard) \<and> forum \<noteq> gem \<and> \<not> (\<forall> x y k. judgesBy x k \<longrightarrow> judgesBy y k \<longrightarrow> size x = size y)"
proof -
 note h = augustines_comparison_with_a_mutable_mind_excludes_equality_with_an_unchanging_standard[where mind=mind and standard=standard and varies=varies, OF assms(1-2)]
 from h assms(3-4) show ?thesis by blast
qed

lemma the_unchanged_opinion_that_a_person_is_sitting_can_become_false_when_its_object_rises:
  fixes earlier later :: "'t"
    and opinion reality :: "'t \<Rightarrow> 'k"
  assumes "opinion earlier = reality earlier"
    "opinion earlier = opinion later"
    "reality earlier \<noteq> reality later"
  shows "(opinion earlier = reality earlier \<and> opinion later \<noteq> reality later) \<and> earlier \<noteq> later \<and> \<not> (\<forall> t. opinion t = reality t)"
proof -
 note h = a_true_opinion_can_become_false_when_only_the_judgment_changes_or_only_the_object_changes[where earlier=earlier and later=later and opinion=opinion and reality=reality, OF assms(1)]
 from h assms show ?thesis by blast
qed

lemma pauls_claim_that_the_spirit_knows_gods_depths_is_compatible_with_the_recipient_learning_what_god_has_given:
  fixes spirit recipient :: "'p"
    and knowsDepths receivesSpirit learnsGifts :: "'p \<Rightarrow> bool"
  assumes "knowsDepths spirit"
    "\<forall> p. knowsDepths p \<longrightarrow> p = spirit"
    "recipient \<noteq> spirit"
    "receivesSpirit recipient"
    "\<forall> p. receivesSpirit p \<longrightarrow> learnsGifts p"
  shows "(knowsDepths spirit \<and> learnsGifts recipient \<and> \<not> knowsDepths recipient) \<and> \<not> (\<forall> p. learnsGifts p \<longrightarrow> knowsDepths p)"
  using assms by blast

lemma making_gods_own_knowledge_explicit_leaves_the_same_restriction_on_which_creatures_can_see_the_law_in_itself:
  fixes god :: "'p"
    and creature blessed :: "'p \<Rightarrow> bool"
  assumes "\<not> creature god"
    "\<forall> p. blessed p \<longrightarrow> creature p"
  shows "(\<forall> p. creature p \<longrightarrow> ((p = god \<or> blessed p) \<longleftrightarrow> blessed p)) \<and> \<not> (\<forall> p. (p = god \<or> blessed p) \<longleftrightarrow> blessed p)"
  using assms by blast

lemma a_judge_can_apply_a_temporal_law_and_a_lawgiver_can_consult_the_eternal_measure_without_either_being_commissioned_to_revise_the_measure_used:
  fixes judge lawgiver :: "'p"
    and temporal eternal :: "'r"
    and applies mayRevise consults :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "applies judge temporal"
    "\<not> mayRevise judge temporal"
    "consults lawgiver eternal"
    "\<not> mayRevise lawgiver eternal"
  shows "(\<not> (\<forall> p r. applies p r \<longrightarrow> mayRevise p r)) \<and> (consults lawgiver eternal \<and> \<not> mayRevise lawgiver eternal) \<and> \<not> (\<forall> p r. consults p r \<longrightarrow> mayRevise p r)"
proof -
 note h = augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it[where official=judge and settledLaw=temporal and applies=applies and mayRevise=mayRevise, OF assms(1-2)]
 from h assms(3-4) show ?thesis by blast
qed

lemma isaiahs_decree_denying_the_poor_a_hearing_and_prejudicing_widows_is_an_enactment_whose_existence_does_not_establish_its_justice:
  fixes decree :: "'r"
    and written deniesPoorHarmsWidows unjust obligatory :: "'r \<Rightarrow> bool"
  assumes "written decree"
    "deniesPoorHarmsWidows decree"
    "\<forall> r. deniesPoorHarmsWidows r \<longrightarrow> unjust r"
    "\<forall> r. unjust r \<longrightarrow> \<not> obligatory r"
  shows "(written decree \<and> unjust decree \<and> \<not> obligatory decree) \<and> \<not> (\<forall> r. written r \<longrightarrow> obligatory r)"
proof -
 have caseOf: "written decree \<and> unjust decree" using assms by blast
 have h: "\<not> (\<forall>r. written r \<longrightarrow> obligatory r)" by (rule isaiahs_reference_to_unjust_decrees_challenges_an_unqualified_requirement_to_follow_all_written_rules[where decree=decree and written=written and unjust=unjust and obligatory=obligatory, OF caseOf assms(4)])
 from h caseOf assms(4) show ?thesis by blast
qed

lemma deriving_the_penal_loss_from_divine_justice_does_not_derive_a_prescription_to_follow_the_resulting_disorder:
  fixes person :: "'p"
    and offense loss impulse :: "'a"
    and performed incurs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and consequence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and permitted prescribed :: "'a \<Rightarrow> bool"
  assumes "performed person offense \<and> \<not> permitted offense"
    "consequence offense loss"
    "\<forall> p a b. performed p a \<longrightarrow> consequence a b \<longrightarrow> incurs p b"
    "\<not> permitted impulse"
    "\<forall> a. prescribed a \<longrightarrow> permitted a"
  shows "(incurs person loss \<and> \<not> permitted offense \<and> \<not> prescribed impulse) \<and> \<not> (\<forall> a. incurs person loss \<longrightarrow> prescribed a)"
proof -
 note h = a_rule_governing_the_loss_of_an_office_can_explain_the_resulting_condition_without_commanding_the_fault_that_brought_about_the_loss[where person=person and offense=offense and loss=loss and performed=performed and incurs=incurs and consequence=consequence and permitted=permitted, OF assms(1-3)]
 from h assms(4-5) show ?thesis by blast
qed

lemma civil_nonintervention_in_a_minor_fault_can_be_justified_by_limited_jurisdiction_while_approval_of_that_fault_would_contradict_the_higher_rule:
  fixes neutral slight :: "'a"
    and indifferentByKind minorFault leftOpen beyondOffice approved permittedAbove :: "'a \<Rightarrow> bool"
  assumes "indifferentByKind neutral"
    "minorFault slight"
    "\<forall> a. minorFault a \<longrightarrow> \<not> indifferentByKind a"
    "\<forall> a. indifferentByKind a \<or> minorFault a \<longrightarrow> leftOpen a"
    "beyondOffice slight"
    "\<not> permittedAbove slight"
    "\<forall> a. approved a \<longrightarrow> permittedAbove a"
  shows "(leftOpen slight \<and> \<not> indifferentByKind slight \<and> beyondOffice slight \<and> \<not> approved slight) \<and> \<not> (\<forall> a. leftOpen a \<longrightarrow> approved a)"
proof -
 note h = a_minor_fault_left_unprohibited_by_the_civil_rule_need_not_be_morally_indifferent_in_its_object[where neutral=neutral and slight=slight and indifferentByKind=indifferentByKind and minorFault=minorFault and leftOpen=leftOpen, OF assms(1-4)]
 from h assms(5-7) show ?thesis by blast
qed

lemma pauls_exception_for_the_one_who_subjects_everything_distinguishes_his_relation_to_the_son_from_the_subjection_predicated_of_the_son:
  fixes father son :: "'p"
    and underSon :: "'p \<Rightarrow> bool"
    and under :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> underSon father"
    "\<forall> p. under p son \<longrightarrow> underSon p"
    "under son father"
  shows "(under son father \<and> \<not> under father son) \<and> son \<noteq> father \<and> \<not> (\<forall> p q. under p q \<longrightarrow> under q p)"
  using assms by blast

lemma the_hebrew_and_latin_sea_boundary_supplies_an_explicit_law_for_waters_which_the_greek_verse_about_earths_foundations_does_not_state:
  fixes latin hebrew greek :: "'w"
    and describesCreation seaBoundary legalTerm earthFoundation :: "'w \<Rightarrow> bool"
  assumes "seaBoundary latin \<and> legalTerm latin \<and> seaBoundary hebrew"
    "earthFoundation greek \<and> \<not> seaBoundary greek"
    "\<forall> w. seaBoundary w \<longrightarrow> describesCreation w"
    "\<forall> w. earthFoundation w \<longrightarrow> describesCreation w"
  shows "(describesCreation latin \<and> describesCreation hebrew \<and> describesCreation greek) \<and> (legalTerm latin \<and> \<not> seaBoundary greek) \<and> \<not> (\<forall> w. describesCreation w \<longrightarrow> seaBoundary w)"
  using assms by blast

lemma the_loss_of_the_order_of_a_living_body_in_augustines_example_does_not_remove_the_reordered_parts_from_the_common_natural_order:
  fixes alive later :: "'t"
    and oneLivingBody constituentsOrdered :: "'t \<Rightarrow> bool"
  assumes "oneLivingBody alive \<and> constituentsOrdered alive"
    "\<not> oneLivingBody later"
    "constituentsOrdered later"
  shows "(constituentsOrdered alive \<and> constituentsOrdered later \<and> \<not> oneLivingBody later) \<and> alive \<noteq> later \<and> \<not> (\<forall> t. constituentsOrdered t \<longrightarrow> oneLivingBody t)"
  using assms by blast

lemma divine_ordering_of_the_consequence_of_desertion_does_not_make_the_desertion_a_good_act_or_reduce_the_divine_goodness:
  fixes deserter creator :: "'p"
    and act :: "'a"
    and deserts :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and incursLoss :: "'p \<Rightarrow> bool"
    and countsAsGood orderedConsequence :: "'a \<Rightarrow> bool"
    and remainsUnharmed :: "'p \<Rightarrow> bool"
  assumes "deserts deserter act"
    "\<forall> p a. deserts p a \<longrightarrow> incursLoss p \<and> \<not> countsAsGood a"
    "\<forall> p a. deserts p a \<longrightarrow> orderedConsequence a"
    "remainsUnharmed creator"
  shows "(incursLoss deserter \<and> \<not> countsAsGood act \<and> orderedConsequence act \<and> remainsUnharmed creator) \<and> \<not> (\<forall> a. orderedConsequence a \<longrightarrow> countsAsGood a)"
  using assms by blast

lemma receiving_the_law_through_angels_and_failing_to_keep_it_distinguishes_its_reception_from_the_origin_and_success_of_obedience:
  fixes hearer :: "'p"
    and rule :: "'r"
    and receivedThroughAngels observes :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and fromGod :: "'r \<Rightarrow> bool"
    and received :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "receivedThroughAngels hearer rule"
    "\<forall> p r. receivedThroughAngels p r \<longrightarrow> received p r"
    "fromGod rule"
    "\<not> observes hearer rule"
  shows "(fromGod rule \<and> received hearer rule \<and> \<not> observes hearer rule) \<and> \<not> (\<forall> p r. fromGod r \<longrightarrow> received p r \<longrightarrow> observes p r)"
  using assms by blast

lemma the_exemplar_of_a_horse_and_that_of_a_human_can_be_distinguished_without_either_being_an_external_pattern_consulted_by_the_creator:
  fixes humanForm horseForm :: "'p"
    and proper internal external consultedOutside :: "'p \<Rightarrow> bool"
  assumes "proper humanForm \<and> proper horseForm"
    "humanForm \<noteq> horseForm"
    "\<forall> x. proper x \<longrightarrow> internal x \<or> external x"
    "\<forall> x. proper x \<longrightarrow> external x \<longrightarrow> consultedOutside x"
    "\<forall> x. \<not> consultedOutside x"
  shows "(internal humanForm \<and> internal horseForm \<and> humanForm \<noteq> horseForm) \<and> \<not> (\<forall> x y. internal x \<longrightarrow> internal y \<longrightarrow> x = y)"
  using assms by blast

lemma testing_a_speech_as_the_ear_tests_words_does_not_give_the_hearer_authority_to_change_the_truth_of_its_content:
  fixes hearer taster :: "'p"
    and speech food :: "'j"
    and testsByHearing testsByTaste discriminates mayLegislate :: "'p \<Rightarrow> 'j \<Rightarrow> bool"
  assumes "testsByHearing hearer speech"
    "testsByTaste taster food"
    "\<forall> p j. testsByHearing p j \<longrightarrow> discriminates p j"
    "\<forall> p j. testsByTaste p j \<longrightarrow> discriminates p j"
    "\<not> mayLegislate hearer speech"
  shows "(discriminates hearer speech \<and> discriminates taster food) \<and> \<not> (\<forall> p j. discriminates p j \<longrightarrow> mayLegislate p j)"
  using assms by blast

lemma a_demonstrated_conclusion_receiving_necessity_from_its_premises_is_distinct_from_a_person_externally_compelled_against_an_inclination:
  fixes groundsOfProof result resistant :: "'e"
    and necessary followsByProof againstInclination :: "'e \<Rightarrow> bool"
    and reasonsFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "necessary groundsOfProof \<and> reasonsFrom result groundsOfProof"
    "\<forall> x y. reasonsFrom x y \<longrightarrow> necessary y \<longrightarrow> necessary x \<and> followsByProof x"
    "\<not> againstInclination result"
    "againstInclination resistant"
  shows "(necessary result \<and> followsByProof result \<and> \<not> againstInclination result) \<and> result \<noteq> resistant \<and> \<not> (\<forall> x. necessary x \<longrightarrow> againstInclination x)"
  using assms by blast

lemma a_psalm_addressing_both_heavenly_lights_and_people_can_place_them_under_one_creating_command_without_ascribing_hearing_to_both:
  fixes light hearer :: "'s"
    and addressed underOrder receivesByHearing :: "'s \<Rightarrow> bool"
  assumes "addressed light \<and> addressed hearer"
    "\<forall> x. addressed x \<longrightarrow> underOrder x"
    "\<not> receivesByHearing light \<and> receivesByHearing hearer"
  shows "(underOrder light \<and> underOrder hearer) \<and> light \<noteq> hearer \<and> \<not> (\<forall> x. underOrder x \<longrightarrow> receivesByHearing x)"
  using assms by blast

end
