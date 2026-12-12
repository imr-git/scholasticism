theory Bodily_Infirmity
  imports Moral_Wounds
begin

lemma bodily_weakness_serves_three_ends:
  fixes penal visible borne_freely endured matter evidence exemplifies :: "'c \<Rightarrow> bool"
  assumes "penal weakness" "visible weakness" "borne_freely weakness" "endured weakness"
    "\<And>c. penal c \<Longrightarrow> borne_freely c \<Longrightarrow> matter c"
    "\<And>c. visible c \<Longrightarrow> evidence c"
    "\<And>c. endured c \<Longrightarrow> borne_freely c \<Longrightarrow> exemplifies c"
  shows "matter weakness \<and> evidence weakness \<and> exemplifies weakness" using assms by blast

lemma satisfaction_needs_an_inward_principle_and_something_borne:
  assumes "charity christ" "\<exists>e. bears christ e \<and> penalty e"
    "\<And>p e. charity p \<Longrightarrow> bears p e \<Longrightarrow> penalty e \<Longrightarrow> effective p e"
  shows "\<exists>e. penalty e \<and> effective christ e" using assms by blast

lemma a_dispensation_can_suspend_the_bodily_effect_of_glory:
  "\<exists>vision ordinary bodily_glory. (\<forall>p. vision p \<longrightarrow> ordinary p \<longrightarrow> bodily_glory p) \<and>
    (\<exists>p::bool. vision p \<and> ordinary p \<and> bodily_glory p) \<and> (\<exists>p. vision p \<and> \<not> bodily_glory p)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>p. p"])
     (simp add: ex_bool_eq)

lemma bearing_anothers_penalty_does_not_transfer_the_fault:
  assumes "\<not> at_fault christ" "at_fault debtor" "bears_for christ debtor"
  shows "christ \<noteq> debtor \<and> (\<exists>p. at_fault p \<and> bears_for christ p) \<and> \<not> at_fault christ"
  using assms by blast

lemma humanity_can_be_manifest_before_divinity_is_recognized:
  "\<exists>human divine. human False \<and> \<not> divine False \<and> divine True \<and> (\<forall>t. divine t \<longrightarrow> human t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"]) simp

lemma material_necessity_is_compatible_with_deliberate_acceptance:
  assumes "assumes_body here" "\<And>w. assumes_body w \<Longrightarrow> ordinary w"
    "\<And>w. ordinary w \<Longrightarrow> follows w death" "consents death" "recoils death"
  shows "follows here death \<and> consents death \<and> recoils death \<and> (\<forall>w. assumes_body w \<longrightarrow> follows w death)"
  using assms by blast

lemma preeminence_does_not_order_every_particular_effect:
  "\<exists>(rank :: bool \<Rightarrow> nat) (efficacy :: bool \<Rightarrow> nat).
    rank False < rank True \<and> efficacy True < efficacy False"
  by (rule exI[of _ "\<lambda>s. if s then 1 else 0"], rule exI[of _ "\<lambda>s. if s then 0 else 1"]) simp

lemma voluntarily_borne_weakness_need_not_be_contracted:
  assumes "exposed christ" "\<not> indebted christ" "\<And>p. contracted p \<Longrightarrow> indebted p"
  shows "exposed christ \<and> \<not> contracted christ \<and> \<not> (\<forall>p. exposed p \<longrightarrow> contracted p)"
  using assms by blast

lemma the_same_bodily_condition_can_have_two_origins:
  assumes fallen: "loss debtor" and material: "corruptible debtor"
    and gift: "\<forall>p. loss p \<longrightarrow> unprotected p"
    and effect: "\<forall>p. corruptible p \<longrightarrow> unprotected p \<longrightarrow> exposed p"
    and assumed: "exposed christ" and sinless: "\<not> loss christ"
  shows "exposed debtor \<and> exposed christ \<and> \<not> (\<forall>p. exposed p \<longrightarrow> loss p)"
proof -
  have "exposed debtor"
    by (rule loss_of_a_preserving_gift_can_account_for_mortality[OF fallen material gift effect])
  with assumed sinless show ?thesis by blast
qed

lemma common_afflictions_preserving_perfection_are_selected:
  assumes "\<And>d. assumed_defect d = (common d \<and> \<not> impairs d)" "common mortality"
    "\<not> impairs mortality" "impairs ignorance" "\<not> common particular"
  shows "assumed_defect mortality \<and> \<not> assumed_defect ignorance \<and> \<not> assumed_defect particular"
  using assms by blast

lemma restoring_a_common_root_reaches_particular_defects:
  assumes "\<And>s d. afflicted s d \<Longrightarrow> susceptible s" "\<not> susceptible after"
  shows "\<forall>d. \<not> afflicted after d" using assms by blast

lemma incompatible_conditions_rule_out_universal_assumption:
  assumes "bears a \<Longrightarrow> \<not> bears b"
  shows "\<not> (\<forall>d. bears d)" using assms by blast

lemma assuming_the_graver_common_defect_can_leave_a_lesser_one:
  "\<exists>common assumed (gravity :: bool \<Rightarrow> nat).
    (\<forall>d. assumed d = common d) \<and> gravity False < gravity True \<and> assumed True \<and> \<not> assumed False"
  by (rule exI[of _ "\<lambda>d. d"], rule exI[of _ "\<lambda>d. d"],
    rule exI[of _ "\<lambda>d. if d then 1 else 0"]) simp

lemma being_able_to_help_is_a_reason_of_fittingness:
  assumes "permits_suffering chosen" "commission"
    "\<And>c. permits_suffering c \<Longrightarrow> enables_help c"
    "\<And>c. commission \<Longrightarrow> enables_help c \<Longrightarrow> fitting c"
  shows "fitting chosen" using assms by blast

lemma common_lineage_does_not_transfer_the_mode_of_incurring_a_debt:
  "\<exists>from_mother vulnerable contracted. from_mother True False \<and> vulnerable False \<and> vulnerable True \<and>
     contracted False \<and> \<not> contracted True"
  by (rule exI[of _ "\<lambda>child mother. child \<and> \<not> mother"], rule exI[of _ "\<lambda>_. True"],
    rule exI[of _ "\<lambda>p. \<not> p"]) simp

end
