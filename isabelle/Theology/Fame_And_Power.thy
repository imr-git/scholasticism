theory Fame_And_Power
  imports Wealth_And_Honor Aquinas_Knowledge
begin

lemma witnesses_to_the_promised_glory_do_not_determine_who_confers_it:
  assumes "source glory = god" "divine god" "\<And>p. divine p \<Longrightarrow> \<not> human p" "\<exists>p. angel p \<and> sees p glory"
  shows "\<not> human (source glory) \<and> (\<exists>p. angel p \<and> sees p glory)" using assms by auto

lemma diffusion_of_a_report_does_not_make_the_report_the_source_of_excellence:
  assumes "accurate \<Longrightarrow> grounds excellence report" "\<not> accurate \<Longrightarrow> \<not> has_good" "grounds report excellence \<Longrightarrow> has_good"
    "\<And>x y. grounds x y \<Longrightarrow> \<not> grounds y x"
  shows "\<not> grounds report excellence" using assms by blast

lemma a_falsely_praised_person_separates_human_fame_from_divine_approval:
  assumes mistake: "\<exists>p. public p \<and> \<not> good p" and unfailing: "\<And>p. divine p \<Longrightarrow> good p"
  shows "(\<not> (\<forall>p. public p \<longleftrightarrow> good p)) \<and> (\<exists>p. public p \<and> \<not> divine p)"
  using fame_can_misidentify[where praised=public and happy=good, OF mistake] mistake unfailing by blast

lemma a_human_report_receives_its_measure_from_the_good_divine_knowledge_produces:
  assumes art: "\<forall>x. effect x \<longrightarrow> known (plan x)" and decision: "\<forall>x. effect x \<longrightarrow> chosen (plan x) x"
    and execute: "\<forall>f x. known f \<longrightarrow> chosen f x \<longrightarrow> produces f x" and actual: "effect subject"
    and truthful: "reported account" and reception: "reported account \<Longrightarrow> measure_for subject account"
    and asymmetric: "\<And>x y. measure_for x y \<Longrightarrow> \<not> measure_for y x"
  shows "(\<exists>f. known f \<and> chosen f subject \<and> produces f subject) \<and> measure_for subject account \<and> \<not> measure_for account subject"
  using productive_knowledge_requires_determination_by_will[where effect=effect and plan=plan and knownForm=known and chosen=chosen and produces=produces, OF art decision execute] actual reception[OF truthful] asymmetric by blast

lemma an_enduring_reputation_can_still_lack_necessary_stability:
  "\<exists>fame :: bool \<Rightarrow> nat \<Rightarrow> bool. (\<forall>t. fame True t) \<and> fame False 0 \<and>
    (\<forall>t. \<not> fame False (Suc t)) \<and> \<not> (\<forall>w t. fame w t)"
proof -
  have not_all: "\<not> (\<forall>(w::bool) (t::nat). w = True \<or> t = 0)"
    by (metis Suc_neq_Zero)
  have stays: "\<forall>t::nat. True = True \<or> t = 0" by simp
  have initial: "False = True \<or> (0::nat) = 0" by simp
  have interrupted: "\<forall>t. \<not> (False = True \<or> Suc t = 0)" by simp
  show ?thesis by (rule exI[of _ "\<lambda>w t. w = True \<or> t = 0"],
    rule conjI[OF stays conjI[OF initial conjI[OF interrupted not_all]]])
qed

lemma likeness_in_power_alone_leaves_open_unlikeness_in_its_exercise:
  assumes "has_power god" "has_power ruler" "\<And>a. can_use god a \<Longrightarrow> \<not> bad a" "\<exists>a. can_use ruler a \<and> bad a"
  shows "(has_power ruler \<and> has_power god) \<and> (\<exists>a. can_use ruler a \<and> \<not> can_use god a)" using assms by blast

lemma the_scope_of_rule_can_extend_benefit_and_harm_to_the_same_people:
  assumes "good_rule a" "bad_rule b" "\<And>x p. good_rule x \<Longrightarrow> subject p \<Longrightarrow> helps x p"
    "\<And>x p. bad_rule x \<Longrightarrow> subject p \<Longrightarrow> harms x p"
  shows "\<forall>p. subject p \<longrightarrow> helps a p \<and> harms b p" using assms by blast

lemma escaping_servitude_can_remove_an_obstacle_and_leave_good_rule_unrealized:
  "\<exists>(free :: nat \<Rightarrow> bool) (uses_well :: nat \<Rightarrow> bool) (happy :: nat \<Rightarrow> bool).
    (\<forall>p. uses_well p \<longrightarrow> free p) \<and> (\<exists>p. \<not> free p \<and> \<not> uses_well p) \<and>
    (\<exists>p. uses_well p \<and> happy p) \<and> (\<exists>p. free p \<and> \<not> uses_well p \<and> \<not> happy p)"
proof -
  have remains: "\<exists>p::nat. p \<noteq> 0 \<and> p \<noteq> 1 \<and> p \<noteq> 1" by (rule exI[of _ 2], simp)
  show ?thesis by (rule exI[of _ "\<lambda>p. p \<noteq> 0"], rule exI[of _ "\<lambda>p. p = 1"], rule exI[of _ "\<lambda>p. p = 1"], use remains in auto)
qed

lemma the_guarded_rulers_fear_defeats_a_claim_to_complete_security:
  fixes holds_office :: "'p \<Rightarrow> bool"
  assumes "holds_office p" "guarded p" "afraid p" "\<And>x. perfect x \<Longrightarrow> \<not> afraid x"
  shows "guarded p \<and> \<not> (\<forall>x. holds_office x \<longrightarrow> perfect x)" using assms by blast

lemma power_fails_the_tests_of_finality_and_good_exercise_independently:
  fixes power ultimate :: "'g"
  assumes origin: "\<exists>x. directed power x" and misuse: "\<exists>a. issues power a \<and> bad a"
    and perfect: "\<And>a. issues ultimate a \<Longrightarrow> \<not> bad a"
  shows "\<not> final_good directed power \<and> power \<noteq> ultimate"
proof
  show "\<not> final_good directed power" using origin unfolding final_good_def by blast
  show "power \<noteq> ultimate" by (rule power_admits_misuse[where issues=issues and evil=bad and power=power and perfect_good=ultimate, OF misuse perfect])
qed

lemma each_of_four_tests_for_external_goods_can_exclude_a_candidate:
  assumes "\<And>p. possesses p h \<Longrightarrow> \<not> evil p" "\<And>p. possesses p h \<Longrightarrow> \<not> lacks p"
    "\<And>p. \<not> injures h p" "\<not> depends_on_fortune h"
  shows "((\<exists>p. possesses p x \<and> evil p) \<longrightarrow> x \<noteq> h) \<and> ((\<exists>p. possesses p x \<and> lacks p) \<longrightarrow> x \<noteq> h) \<and>
     ((\<exists>p. injures x p) \<longrightarrow> x \<noteq> h) \<and> (depends_on_fortune x \<longrightarrow> x \<noteq> h)" using assms by metis

end
