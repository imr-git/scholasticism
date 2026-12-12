theory Whose_Good_Follows_From_The_Withdrawal
  imports Aquinas_GraceMeritAndTheOrderOfEffects The_Closed_Window_And_The_Withdrawal_Of_Light
begin

lemma deriving_some_good_from_every_permitted_evil_does_not_locate_that_good_in_the_sufferer_without_a_further_identification:
  fixes patient :: "'p"
    and blinded :: "'p \<Rightarrow> bool"
    and profits :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "blinded patient"
    "\<forall> p. blinded p \<longrightarrow> (\<exists> q. profits p q)"
    "\<forall> p q. profits p q \<longrightarrow> p = q"
  shows "profits patient patient"
  using assms by metis

lemma a_good_realized_for_a_martyr_can_satisfy_an_existential_claim_about_good_without_realizing_the_good_for_the_person_whose_fault_is_permitted:
  fixes tyrant martyr :: "'p"
    and harm :: "'e"
    and hasFault :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and getsGood :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasFault tyrant harm"
    "getsGood martyr harm \<and> \<not> getsGood tyrant harm"
  shows "(\<exists> p. getsGood p harm) \<and> tyrant \<noteq> martyr \<and> \<not> (\<forall> p e. hasFault p e \<longrightarrow> (\<exists> q. getsGood q e) \<longrightarrow> getsGood p e)"
  using assms by metis

lemma the_physicians_bitter_medicine_implies_healing_for_every_patient_only_if_lack_of_that_aim_implies_delight_in_the_persons_loss:
  fixes patient :: "'p"
    and blinded healingFor delightsInLoss :: "'p \<Rightarrow> bool"
  assumes "blinded patient"
    "\<forall> p. \<not> delightsInLoss p"
    "\<forall> p. blinded p \<longrightarrow> \<not> healingFor p \<longrightarrow> delightsInLoss p"
  shows "healingFor patient"
  using assms by blast

lemma approval_of_justice_in_a_judgment_can_coexist_with_the_absence_of_delight_in_the_loss_considered_in_itself:
  fixes justice loss :: "'r"
    and delightsIn :: "'r \<Rightarrow> bool"
  assumes "delightsIn justice"
    "\<not> delightsIn loss"
  shows "justice \<noteq> loss \<and> (\<exists> x. delightsIn x) \<and> \<not> (\<forall> x. delightsIn x)"
  using assms by metis

lemma the_conversion_of_some_of_peters_hearers_reaches_every_blinded_person_only_if_impartiality_requires_an_identical_gratuitous_outcome:
  fixes hearer :: "'p"
    and blinded compunct converted :: "'p \<Rightarrow> bool"
    and impartial :: "bool"
  assumes "blinded hearer \<and> compunct hearer"
    "\<forall> p. compunct p \<longrightarrow> converted p"
    "impartial"
    "impartial \<longrightarrow> (\<exists> p. blinded p \<and> converted p) \<longrightarrow> (\<forall> q. blinded q \<longrightarrow> converted q)"
  shows "\<forall> q. blinded q \<longrightarrow> converted q"
  using assms by blast

lemma different_gratuitous_benefits_can_coexist_with_each_persons_receiving_the_agreed_due:
  fixes early late :: "'k"
    and paid due :: "'k \<Rightarrow> nat"
  assumes "paid early = paid late"
    "due early \<le> paid early"
    "due late \<le> paid late"
    "due late < due early"
  shows "(due early \<le> paid early \<and> due late \<le> paid late) \<and> \<not> (paid early - due early = paid late - due late)"
proof -
 note r = granting_unequal_surpluses_can_leave_each_workers_agreed_due_intact[where early=early and late=late and paid=paid and baseline=due, OF assms]
 from r show ?thesis by auto
qed

lemma the_pauline_prohibition_of_doing_evil_for_good_reaches_judicial_deprivation_only_if_its_evil_has_the_same_sense_as_deliberate_wrong:
  fixes withdrawal :: "'e"
    and evil inflictedForGood :: "'e \<Rightarrow> bool"
  assumes "evil withdrawal"
    "\<forall> e. evil e \<longrightarrow> \<not> inflictedForGood e"
  shows "\<not> inflictedForGood withdrawal"
  using assms by blast

lemma the_prohibition_on_committing_a_fault_for_good_can_hold_alongside_a_penalty_ordered_to_a_good_end:
  fixes judged :: "'e"
    and fault penalty inflictedForGood :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. fault e \<longrightarrow> \<not> inflictedForGood e"
    "penalty judged \<and> inflictedForGood judged"
  shows "(penalty judged \<and> \<not> fault judged) \<and> \<not> (\<forall> e. penalty e \<longrightarrow> \<not> inflictedForGood e)"
  using assms by blast

lemma temporary_blindness_can_be_ordered_to_healing_by_mercy_without_every_person_affected_by_it_sharing_the_same_outcome:
  fixes healed persistent :: "'p"
    and blinded orderedToHealing medicinal converted :: "'p \<Rightarrow> bool"
  assumes "blinded healed \<and> blinded persistent"
    "orderedToHealing healed"
    "\<forall> p. orderedToHealing p \<longrightarrow> medicinal p"
    "\<forall> p. medicinal p \<longrightarrow> converted p"
    "\<not> converted persistent"
  shows "(\<exists> p. blinded p \<and> medicinal p) \<and> (converted healed \<and> \<not> converted persistent) \<and> \<not> (\<forall> p. blinded p \<longrightarrow> converted p)"
proof -
 have v: "blinded healed" using assms(1) by blast
 note r = a_temporal_privation_can_serve_a_medicinal_end[where blindness=blinded and orderedToHealing=orderedToHealing and medicinal=medicinal and a=healed, OF v assms(2,3)]
 from r assms show ?thesis by blast
qed

end
