theory The_Gravity_Of_An_Offense_And_Public_Grounds_For_Judgment
  imports Justice_And_Judicial_Office The_Object_Received_And_The_Profession_Made
begin

lemma equating_pauline_guilt_with_the_gravest_offense_requires_reading_the_glosss_comparison_as_equality_of_gravity:
  fixes unworthy passion :: "'f"
    and like :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and greatest :: "'f \<Rightarrow> bool"
  assumes "like unworthy passion"
    "greatest passion"
    "\<forall> a b. like a b \<longrightarrow> greatest b \<longrightarrow> greatest a"
  shows "greatest unworthy"
  using assms by blast

lemma a_common_reference_to_christs_body_does_not_transfer_the_intention_present_in_a_direct_offense_to_the_unworthy_communicant:
  fixes passion reception :: "'f"
    and christ :: "'p"
    and concerns :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and intendsInjury :: "'f \<Rightarrow> bool"
  assumes "concerns passion christ \<and> concerns reception christ"
    "intendsInjury passion \<and> \<not> intendsInjury reception"
  shows "\<not> (\<forall> a b p. concerns a p \<longrightarrow> concerns b p \<longrightarrow> intendsInjury a \<longrightarrow> intendsInjury b)"
  using assms by blast

lemma the_comparison_of_a_false_sign_of_affection_with_judass_kiss_does_not_yield_a_maximum_without_a_rule_for_transferring_rank:
  fixes kiss unworthy other :: "'f"
    and sameSign noLighter :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and maximal :: "'f \<Rightarrow> bool"
  assumes "sameSign unworthy kiss"
    "maximal kiss"
    "\<forall> a b. sameSign a b \<longrightarrow> maximal b \<longrightarrow> maximal a"
    "noLighter other unworthy"
    "\<forall> a b. noLighter a b \<longrightarrow> maximal b \<longrightarrow> maximal a"
  shows "maximal other"
  using assms by blast

lemma loss_of_charitys_fervor_and_loss_of_the_unity_signified_by_the_meal_sustain_different_comparisons:
  fixes first second :: "'f"
    and hindersFervor hindersUnion :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "hindersFervor first second"
    "\<not> hindersUnion first second"
  shows "\<not> (\<forall> a b. hindersFervor a b \<longrightarrow> hindersUnion a b)"
  using assms by blast

lemma moving_from_a_ranking_of_spiritual_and_bodily_impurity_to_the_ranking_of_offenses_requires_a_transfer_between_the_two_relations:
  fixes spiritual bodily :: "'f"
    and reception insult :: "'a"
    and worseCondition :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and condition :: "'a \<Rightarrow> 'f"
    and worseAct :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "worseCondition spiritual bodily"
    "condition reception = spiritual"
    "condition insult = bodily"
    "\<forall> a b. worseCondition (condition a) (condition b) \<longrightarrow> worseAct a b"
  shows "worseAct reception insult"
  using assms by metis

lemma a_person_capable_of_grace_and_an_irreverent_act_intended_as_an_insult_have_morally_different_attributes:
  fixes deliberate unworthy :: "'f"
    and wrong intendsInsult :: "'f \<Rightarrow> bool"
  assumes "wrong deliberate \<and> wrong unworthy"
    "intendsInsult deliberate \<and> \<not> intendsInsult unworthy"
  shows "(wrong deliberate \<and> intendsInsult deliberate) \<and> \<not> (\<forall> f. wrong f \<longrightarrow> intendsInsult f)"
  using assms by blast

lemma augustines_reading_of_the_sin_in_john_fifteen_supplies_a_candidate_above_unworthy_reception_in_the_counterargument:
  fixes unbelief reception :: "'f"
    and retains opposesRemission :: "'f \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "retains unbelief"
    "\<forall> f. retains f \<longrightarrow> opposesRemission f"
    "\<forall> f. opposesRemission f \<longrightarrow> graver f reception"
  shows "\<exists> f. graver f reception"
  using assms by blast

lemma the_ordering_of_sacramental_and_direct_offenses_allows_a_sacramental_offense_to_be_grave_without_holding_the_highest_rank:
  fixes direct sacramental created :: "'d"
    and graver :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "graver direct sacramental"
    "graver sacramental created"
    "\<forall> a b. graver a b \<longrightarrow> \<not> graver b a"
  shows "graver sacramental created \<and> \<not> (\<forall> d. d \<noteq> sacramental \<longrightarrow> graver sacramental d)"
  using assms by metis

lemma matthews_prohibition_applies_to_every_sinner_requesting_reception_only_under_a_universal_reading_of_its_figured_class:
  fixes person :: "'p"
    and sinner inFigure mayGive :: "'p \<Rightarrow> bool"
  assumes "sinner person"
    "\<forall> p. sinner p \<longrightarrow> inFigure p"
    "\<forall> p. inFigure p \<longrightarrow> \<not> mayGive p"
  shows "\<not> mayGive person"
  using assms by blast

lemma a_minister_who_knows_a_fault_privately_cannot_infer_that_it_is_established_for_public_discipline:
  fixes caseOfFault :: "'f"
    and privatelyKnown publiclyEstablished refusal :: "'f \<Rightarrow> bool"
  assumes "privatelyKnown caseOfFault"
    "\<not> publiclyEstablished caseOfFault"
    "\<forall> f. refusal f \<longrightarrow> publiclyEstablished f"
  shows "\<not> (\<forall> f. privatelyKnown f \<longrightarrow> publiclyEstablished f) \<and> \<not> refusal caseOfFault"
proof -
  have limits: "\<not> (\<forall> f. privatelyKnown f \<longrightarrow> publiclyEstablished f)"
    by (rule private_knowledge_and_evidence_available_to_a_public_office_can_differ[where personallyKnown=privatelyKnown and establishedOnRecord=publiclyEstablished and fact=caseOfFault, OF assms(1,2)])
  from limits assms(2,3) show ?thesis by blast
qed

lemma the_lesser_evil_argument_requires_taking_what_is_less_harmful_to_the_recipient_as_a_sufficient_warrant_for_the_ministers_choice:
  fixes exposure sinfulReception :: "'a"
    and less :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and shouldChoose :: "'a \<Rightarrow> bool"
  assumes "less exposure sinfulReception"
    "\<forall> a b. less a b \<longrightarrow> shouldChoose a"
  shows "shouldChoose exposure"
  using assms by blast

lemma a_rule_against_doing_wrong_to_prevent_anothers_fault_blocks_the_transfer_from_a_comparison_of_harms_to_permission:
  fixes simulation :: "'a"
    and prevents violates mayDo :: "'a \<Rightarrow> bool"
  assumes "prevents simulation"
    "violates simulation"
    "\<forall> a. violates a \<longrightarrow> \<not> mayDo a"
  shows "(prevents simulation \<and> \<not> mayDo simulation) \<and> \<not> (\<forall> a. prevents a \<longrightarrow> mayDo a)"
  using assms by blast

lemma the_precedent_of_an_ordeal_could_yield_a_reason_to_withhold_the_meal_only_if_the_precedent_still_licensed_that_use:
  fixes trial :: "'r"
    and historical current mayEmploy :: "'r \<Rightarrow> bool"
  assumes "historical trial"
    "\<forall> r. historical r \<longrightarrow> current r"
    "\<forall> r. current r \<longrightarrow> mayEmploy r"
  shows "mayEmploy trial"
  using assms by blast

lemma an_abrogated_ordeal_cannot_supply_the_evidence_required_for_public_judgment:
  fixes formerRule :: "'r"
    and attested abrogated valid :: "'r \<Rightarrow> bool"
  assumes "attested formerRule"
    "abrogated formerRule"
    "\<forall> r. abrogated r \<longrightarrow> \<not> valid r"
  shows "(attested formerRule \<and> \<not> valid formerRule) \<and> \<not> (\<forall> r. attested r \<longrightarrow> valid r)"
  using assms by blast

lemma the_psalter_commentary_prohibiting_the_stewards_exclusion_of_the_rich_from_the_table_requires_an_interpretation_of_the_persons_under_that_name:
  fixes person :: "'p"
    and named protectedFromExclusion :: "'p \<Rightarrow> bool"
  assumes "named person"
    "\<forall> p. named p \<longrightarrow> protectedFromExclusion p"
  shows "\<exists> p. named p \<and> protectedFromExclusion p"
  using assms by blast

lemma private_admonition_and_the_absence_of_public_grounds_for_refusal_can_coexist_with_the_rule_of_admission_after_reconciliation:
  fixes concealed reconciled :: "'p"
    and knows manifest mayWarn mayRefuse restored admitted :: "'p \<Rightarrow> bool"
  assumes "knows concealed"
    "\<not> manifest concealed"
    "\<forall> p. knows p \<longrightarrow> mayWarn p"
    "\<forall> p. mayRefuse p \<longrightarrow> manifest p"
    "restored reconciled"
    "\<forall> p. restored p \<longrightarrow> admitted p"
  shows "(mayWarn concealed \<and> \<not> mayRefuse concealed) \<and> admitted reconciled"
proof -
  have scope: "mayWarn concealed \<and> \<not> mayRefuse concealed"
    by (rule private_knowledge_of_a_fault_can_warrant_admonition_without_warranting_public_refusal[where caseOfFault=concealed and knownPrivately=knows and publiclyEstablished=manifest and admonitionPossible=mayWarn and publicRefusalWarranted=mayRefuse, OF assms(1-4)])
  from scope assms(5,6) show ?thesis by blast
qed

end
