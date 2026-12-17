theory Intellect_Passion_And_Self_Motion
  imports Willing_The_Good_And_Its_Means Moral_Movers
begin

lemma knowledge_of_the_good_can_precede_affection_without_settling_whether_the_will_acts:
  fixes idle active :: "'occasion"
    and objectOf :: "'occasion \<Rightarrow> 'good"
    and recognized :: "'good \<Rightarrow> bool"
    and elicited :: "'occasion \<Rightarrow> bool"
  assumes same: "objectOf idle = objectOf active"
    and known: "recognized (objectOf idle)"
    and later: "elicited active"
    and notYet: "\<not> elicited idle"
  shows "recognized (objectOf active) \<and> \<not> ((\<forall> s. recognized (objectOf s) \<longrightarrow> elicited s)) \<and> \<not> ((\<exists> byObject. (\<forall> s. elicited s \<longleftrightarrow> byObject (objectOf s))))"
proof -
  have varies: "\<not> (\<exists>byObject. \<forall>s. elicited s \<longleftrightarrow> byObject (objectOf s))"
  proof
    assume "\<exists>byObject. \<forall>s. elicited s \<longleftrightarrow> byObject (objectOf s)"
    then obtain f where all: "\<forall>s. elicited s \<longleftrightarrow> f (objectOf s)" by blast
    from all later have "f (objectOf active)" by blast
    with same have "f (objectOf idle)" by simp
    with all notYet show False by blast
  qed
  with same known notYet show ?thesis by auto
qed

lemma a_picture_and_a_practical_appraisal_supply_different_conditions_for_appetite:
  fixes picture judged :: "'presentation"
    and hasForm evaluated appetitive :: "'presentation \<Rightarrow> bool"
  assumes shown: "hasForm picture"
    and neutral: "\<not> evaluated picture"
    and other: "hasForm judged"
    and practical: "evaluated judged"
    and rule: "(\<forall> x. appetitive x \<longleftrightarrow> hasForm x \<and> evaluated x)"
  shows "\<not> appetitive picture \<and> appetitive judged \<and> \<not> ((\<forall> x. hasForm x \<longrightarrow> appetitive x))"
using assms by blast

lemma mutual_motion_between_intellect_and_will_is_consistent_when_the_respect_is_named:
  fixes intellect will :: "'faculty"
    and object :: "'good"
    and presents :: "'faculty \<Rightarrow> 'good \<Rightarrow> bool"
    and specifies exercises :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
    and underUniversal :: "'faculty \<Rightarrow> bool"
  assumes representation: "presents intellect object"
    and form: "(\<forall> f g. presents f g \<longrightarrow> specifies f will)"
    and particular: "underUniversal intellect"
    and command: "(\<forall> f. underUniversal f \<longrightarrow> exercises will f)"
    and different: "\<not> exercises intellect will"
  shows "specifies intellect will \<and> exercises will intellect \<and> \<not> ((\<forall> a b. specifies a b \<longrightarrow> exercises a b))"
proof -
  have prior: "specifies intellect will \<and> exercises will intellect"
    by (rule intellect_specifies_will[where presents=presents and specifies=specifies and exercises=exercises and underUniversal=underUniversal and intellect=intellect and will=will and subordinate=intellect and object=object, OF representation form particular command])
  with different show ?thesis by blast
qed

lemma one_sensible_option_can_win_approval_in_anger_and_lose_it_in_calm:
  fixes anger calm :: "'state"
    and option :: "'good"
    and suitable movesAsObject :: "'state \<Rightarrow> 'good \<Rightarrow> bool"
  assumes disposition: "suitable anger option \<and> \<not> suitable calm option"
    and presentation: "(\<forall> s g. movesAsObject s g \<longleftrightarrow> suitable s g)"
  shows "anger \<noteq> calm \<and> movesAsObject anger option \<and> \<not> movesAsObject calm option \<and> \<not> ((\<exists> byItem. (\<forall> s g. movesAsObject s g \<longleftrightarrow> byItem g)))"
proof -
  have prior: "movesAsObject anger option \<and> \<not> movesAsObject calm option"
    by (rule passion_changes_apparent_suitability[where suitable=suitable and movesAsObject=movesAsObject and anger=anger and calm=calm and option=option, OF disposition presentation])
  have varies: "\<not> (\<exists>byItem. \<forall>s g. movesAsObject s g \<longleftrightarrow> byItem g)" using prior by blast
  with prior show ?thesis by auto
qed

lemma a_particular_passion_can_influence_a_singular_choice_without_supplying_a_universal_effect:
  fixes here elsewhere :: "'case"
    and scope touched chose :: "'case \<Rightarrow> bool"
  assumes general: "(\<forall> x. scope x)"
    and singular: "touched here"
    and choice: "chose here"
    and elsewhereFree: "\<not> touched elsewhere"
  shows "(scope here \<and> chose here \<and> touched here) \<and> scope elsewhere \<and> here \<noteq> elsewhere \<and> \<not> ((\<forall> x. scope x \<longrightarrow> touched x))"
using assms by blast

lemma political_rule_allows_a_contrary_movement_in_what_is_governed:
  fixes resisted followed :: "'occasion"
    and commands complies resists influences :: "'occasion \<Rightarrow> bool"
  assumes both: "commands resisted \<and> commands followed"
    and obedient: "complies followed"
    and contrary: "resists resisted"
    and opposition: "(\<forall> x. resists x \<longrightarrow> \<not> complies x)"
    and pressure: "influences resisted"
  shows "commands resisted \<and> influences resisted \<and> resisted \<noteq> followed \<and> \<not> ((\<forall> x. commands x \<longrightarrow> complies x))"
using assms by blast

lemma being_actual_in_the_end_and_potential_with_respect_to_the_means_requires_two_respects:
  fixes health physician :: "'good"
    and wills :: "'good \<Rightarrow> bool"
    and deliberated movesToward :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes actual: "wills health"
    and undetermined: "\<not> wills physician"
    and counsel: "deliberated health physician"
    and transfer: "(\<forall> e m. wills e \<longrightarrow> deliberated e m \<longrightarrow> movesToward e m)"
  shows "health \<noteq> physician \<and> ((\<exists> e. wills e \<and> movesToward e physician)) \<and> \<not> ((\<forall> e m. deliberated e m \<longrightarrow> wills e \<longrightarrow> wills m))"
proof -
  have prior: "\<exists>e. wills e \<and> movesToward e physician"
    by (rule willed_end_moves_will_to_means[where wills=wills and deliberated=deliberated and selfMovesToward=movesToward and health=health and physician=physician, OF actual counsel transfer])
  with actual counsel undetermined show ?thesis by blast
qed

lemma presence_of_the_faculty_can_be_constant_while_its_act_of_willing_an_end_varies:
  fixes first second :: "'occasion"
    and present willsEnd movesItself :: "'occasion \<Rightarrow> bool"
  assumes always: "(\<forall> x. present x)"
    and before: "\<not> willsEnd first"
    and after: "movesItself second"
    and condition: "(\<forall> x. movesItself x \<longrightarrow> willsEnd x)"
  shows "present first \<and> present second \<and> first \<noteq> second \<and> \<not> ((\<forall> x. present x \<longrightarrow> movesItself x))"
using assms by blast

lemma two_immediate_explanations_of_a_choice_can_answer_different_questions:
  fixes objectCause endCause :: "'source"
    and specifyingRespect exercise :: "'respect"
    and mover :: "'respect \<Rightarrow> 'source"
  assumes intellectual: "mover specifyingRespect = objectCause"
    and voluntary: "mover exercise = endCause"
    and different: "objectCause \<noteq> endCause"
  shows "specifyingRespect \<noteq> exercise \<and> \<not> ((\<exists> source. (\<forall> respect. mover respect = source)))"
proof -
  have apart: "specifyingRespect \<noteq> exercise" using intellectual voluntary different by auto
  have no: "\<not> (\<exists>s. \<forall>r. mover r = s)"
  proof
    assume "\<exists>s. \<forall>r. mover r = s"
    then obtain s where all: "\<forall>r. mover r = s" by blast
    have "objectCause = endCause" using all[rule_format, of specifyingRespect] all[rule_format, of exercise] intellectual voluntary by simp
    with different show False by blast
  qed
  from apart no show ?thesis by blast
qed

lemma the_pilot_can_direct_a_subordinate_work_that_the_builder_executes:
  fixes pilot builder :: "'art" and voyage construction :: "'work"
    and executes commands ordersTo considers :: "'art \<Rightarrow> 'work \<Rightarrow> bool"
  assumes steers: "executes pilot voyage" and commissions: "commands pilot construction"
    and builds: "executes builder construction" and purpose: "ordersTo builder voyage"
    and division: "\<not> executes builder voyage" and delegated: "\<not> executes pilot construction"
    and practical: "\<forall>a x. executes a x \<or> commands a x \<or> ordersTo a x \<longrightarrow> considers a x"
  shows "pilot \<noteq> builder \<and> considers pilot construction \<and> considers builder voyage \<and>
    (commands pilot construction \<and> executes builder construction) \<and> \<not> (\<forall>a x. commands a x \<longrightarrow> executes a x)"
proof -
  have prior: "pilot \<noteq> builder \<and> considers pilot voyage \<and> considers pilot construction \<and> considers builder voyage \<and> considers builder construction"
    by (rule command_and_execution_distinguish_the_pilot_and_builder_while_both_consider_the_voyage[where pilot=pilot and builder=builder and voyage=voyage and construction=construction and executes=executes and commands=commands and ordersTo=ordersTo and considers=considers, OF steers commissions builds purpose division practical])
  from prior commissions builds delegated show ?thesis by blast
qed

end
