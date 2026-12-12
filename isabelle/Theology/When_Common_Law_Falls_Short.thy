theory When_Common_Law_Falls_Short
  imports Good_Counsel_Ordinary_And_Exceptional_Judgment_Disputed Prudence_And_Its_Parts
begin

lemma an_object_one_can_investigate_and_judge_can_still_lie_beyond_command:
  fixes seek judge feasible command :: "'a \<Rightarrow> bool"
  assumes astronomy: "seek star \<and> judge star \<and> \<not> feasible star"
    and choice: "command course" and scope: "\<forall>x. command x \<longrightarrow> feasible x"
  shows "(seek star \<and> judge star \<and> \<not> command star) \<and> feasible course \<and> star \<noteq> course"
  using assms by auto

lemma a_single_counsel_under_prudence_can_be_immediately_elicited_by_a_distinct_habit:
  fixes directs elicits :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
  assumes higher: "directs prudence search" and proximate: "elicits counsel search"
    and mediated: "\<not> elicits prudence search"
  shows "(\<exists>h. h \<noteq> prudence \<and> elicits h search \<and> directs prudence search) \<and>
    \<not> (\<forall>h. directs h search \<longrightarrow> elicits h search)"
proof -
  have roles: "directs prudence search \<and> elicits counsel search \<and> prudence \<noteq> counsel"
    by (rule directing_an_inquiry_and_eliciting_that_inquiry_can_be_ascribed_to_different_habits[where directs=directs and elicits=elicits and prudence=prudence and eubulia=counsel and inquiry=search, OF higher proximate mediated])
  have one: "\<exists>h. h \<noteq> prudence \<and> elicits h search \<and> directs prudence search"
  proof (rule exI[of _ counsel])
    show "counsel \<noteq> prudence \<and> elicits counsel search \<and> directs prudence search" using roles by auto
  qed
  have fails: "\<not> (\<forall>h. directs h search \<longrightarrow> elicits h search)" using higher mediated by auto
  show ?thesis by (rule conjI[OF one fails])
qed

lemma a_sound_verdict_can_fail_in_execution_while_both_subordinate_acts_serve_command:
  fixes act :: "'h \<Rightarrow> 'a" and ordered :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and serves :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and judges executes :: "'p \<Rightarrow> bool"
  assumes delib: "ordered (act counsel) (act prudence)" and decision: "ordered (act verdict) (act prudence)"
    and priority: "\<forall>x y. ordered (act x) (act y) \<longrightarrow> serves x y"
    and sound: "judges wavering" and failure: "\<not> executes wavering"
  shows "(serves counsel prudence \<and> serves verdict prudence) \<and> \<not> (\<forall>p. judges p \<longrightarrow> executes p)"
proof -
  have order: "serves counsel prudence \<and> serves verdict prudence"
    by (rule counsel_and_judgment_are_ordered_to_command[where perfectedAct=act and ordered=ordered and subordinate=serves and counsel=counsel and verdictHabit=verdict and prudence=prudence, OF delib decision priority])
  show ?thesis using order sound failure by blast
qed

lemma a_shared_art_of_search_need_not_supply_one_proper_principle_for_all_verdicts:
  "(\<forall>d::bool. True) \<and> (\<forall>d::bool. \<exists>r. d = r) \<and> \<not> (\<exists>r. \<forall>d::bool. d = r)"
  by auto

lemma failure_of_the_common_rule_alone_does_not_supply_an_exceptional_verdict:
  fixes covers natural :: "'c \<Rightarrow> bool"
  assumes ordinary: "covers usual" and defect: "\<not> covers exceptional" and reason: "natural exceptional"
    and open_case: "\<not> covers unresolved \<and> \<not> natural unresolved"
  shows "(covers usual \<and> \<not> (\<not> covers usual \<and> natural usual)) \<and>
    (\<not> covers exceptional \<and> natural exceptional) \<and> \<not> (\<forall>c. \<not> covers c \<longrightarrow> \<not> covers c \<and> natural c)"
  using assms by blast

lemma temporal_requirements_species_and_allied_habits_can_belong_to_one_division_in_three_senses:
  "(\<forall>k::prudential_part_kind. \<exists>p. prudential_kind p = k) \<and>
   (\<forall>p. p = Memory \<or> p = Understanding \<or> p = Foresight \<or> p = Caution \<or> p = Teachableness \<longrightarrow> prudential_kind p = Integral_Part) \<and>
   (\<forall>p. p = Household \<or> p = Royal \<longrightarrow> prudential_kind p = Subjective_Part) \<and>
   (\<forall>p. p = Sound_Counsel \<or> p = Ordinary_Judgment \<or> p = Exceptional_Judgment \<longrightarrow> prudential_kind p = Potential_Part)"
  using each_sense_of_a_part_has_a_different_kind_of_witness by auto

end
