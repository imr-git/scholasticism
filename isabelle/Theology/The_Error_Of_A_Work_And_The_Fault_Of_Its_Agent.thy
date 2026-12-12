theory The_Error_Of_A_Work_And_The_Fault_Of_Its_Agent
  imports Moral_Imputation Reason_And_The_Measure_Of_Willing
begin

lemma a_defective_product_points_to_a_defect_in_generation_without_being_the_generating_act:
  fixes outcome :: "'product"
    and produces :: "'process \<Rightarrow> 'product \<Rightarrow> bool"
    and failure :: "'process \<Rightarrow> bool"
    and defective :: "'product \<Rightarrow> bool"
    and defectName :: "'product \<Rightarrow> bool"
  assumes given: "defective outcome"
    and origin: "(\<forall> y. defective y \<longrightarrow> (\<exists> a. produces a y \<and> failure a))"
    and denomination: "(\<forall> a y. failure a \<longrightarrow> produces a y \<longrightarrow> defectName y)"
  shows "defectName outcome \<and> ((\<exists> a. failure a \<and> produces a outcome))"
using assms by blast

lemma an_attained_proximate_end_can_coexist_with_failure_of_order_to_happiness:
  fixes chosen :: "'act"
    and near happiness :: "'end"
    and attains ordered :: "'act \<Rightarrow> 'end \<Rightarrow> bool"
  assumes success: "attains chosen near"
    and properEnd: "ordered chosen near"
    and defect: "\<not> ordered chosen happiness"
  shows "(near \<noteq> happiness \<and> attains chosen near) \<and> \<not> ((\<forall> a e. attains a e \<longrightarrow> ordered a happiness))"
using assms by metis

lemma a_punishment_suffered_and_a_disordered_choice_distinguish_evil_from_sin:
  fixes choice penalty :: "'case"
    and willed evil departs disordered sinful :: "'case \<Rightarrow> bool"
  assumes own: "willed choice"
    and bad: "evil choice"
    and affliction: "evil penalty \<and> \<not> willed penalty"
    and departure: "(\<forall> a. willed a \<longrightarrow> evil a \<longrightarrow> departs a)"
    and order: "(\<forall> a. departs a \<longrightarrow> disordered a)"
    and fault: "(\<forall> a. willed a \<longrightarrow> disordered a \<longrightarrow> sinful a)"
    and actualSin: "(\<forall> a. sinful a \<longrightarrow> willed a)"
  shows "(sinful choice \<and> \<not> sinful penalty) \<and> \<not> ((\<forall> a. evil a \<longrightarrow> sinful a))"
proof -
 have c: "sinful choice" by (rule moral_evil_as_departure_from_rule[where voluntary=willed and evil=evil and departs=departs and disordered=disordered and sinful=sinful and a=choice, OF own bad departure order fault])
 show ?thesis using c affliction actualSin by blast
qed

lemma an_interior_wish_can_violate_the_supreme_rule_and_a_good_choice_preserve_the_proximate_rule:
  fixes wish uprightChoice :: "'act"
    and desire againstLaw sinful enacted good followsReason conformsLaw right :: "'act \<Rightarrow> bool"
  assumes inward: "desire wish"
    and violates: "againstLaw wish"
    and definitionOfSin: "(\<forall> a. desire a \<longrightarrow> againstLaw a \<longrightarrow> sinful a)"
    and unperformed: "\<not> enacted wish"
    and goodAct: "good uprightChoice"
    and measure: "(\<forall> a. good a \<longrightarrow> followsReason a \<and> conformsLaw a)"
    and rectitude: "(\<forall> a. followsReason a \<longrightarrow> conformsLaw a \<longrightarrow> right a)"
  shows "(sinful wish \<and> \<not> ((\<forall> a. sinful a \<longrightarrow> enacted a))) \<and> right uprightChoice"
proof -
 have interior: "sinful wish \<and> \<not> (\<forall>a. sinful a \<longrightarrow> enacted a)"
 by (rule an_unexecuted_desire_can_fall_under_augustines_definition_of_sin[where wish=wish and desire=desire and opposedToLaw=againstLaw and sinful=sinful and externallyDone=enacted, OF inward violates definitionOfSin unperformed])
 show ?thesis using interior goodAct measure rectitude by blast
qed

lemma a_failure_in_nature_and_a_blameworthy_voluntary_failure_have_different_principles_of_imputation:
  fixes choice spontaneous :: "'act"
    and voluntary controlled imputable evil blame error :: "'act \<Rightarrow> bool"
  assumes owned: "voluntary choice"
    and defect: "evil choice"
    and mastery: "(\<forall> a. voluntary a \<longrightarrow> controlled a)"
    and attribution: "(\<forall> a. controlled a \<longrightarrow> imputable a)"
    and reproof: "(\<forall> a. imputable a \<longrightarrow> evil a \<longrightarrow> blame a)"
    and natural: "error spontaneous \<and> \<not> controlled spontaneous"
    and requires: "(\<forall> a. blame a \<longrightarrow> controlled a)"
  shows "(blame choice \<and> \<not> blame spontaneous) \<and> \<not> ((\<forall> a. error a \<longrightarrow> blame a))"
proof -
 have c: "blame choice" by (rule voluntary_mastery_and_blame[where voluntary=voluntary and controlled=controlled and imputable=imputable and evil=evil and blameworthy=blame and a=choice, OF owned defect mastery attribution reproof])
 show ?thesis using c natural requires by blast
qed

lemma a_willful_fraud_can_hit_the_craftsmans_design_while_a_good_product_can_miss_that_design:
  fixes fraud misfire :: "'case"
    and intended produced :: "'case \<Rightarrow> 'product"
    and badWork goodWork :: "'product"
    and craftError moralFault deceives :: "'case \<Rightarrow> bool"
  assumes aims: "intended fraud = badWork \<and> intended misfire = badWork"
    and works: "produced fraud = badWork \<and> produced misfire = goodWork"
    and opposed: "badWork \<noteq> goodWork"
    and technical: "(\<forall> c. craftError c \<longleftrightarrow> produced c \<noteq> intended c)"
    and deception: "deceives fraud"
    and commonEnd: "(\<forall> c. deceives c \<longrightarrow> moralFault c)"
  shows "(moralFault fraud \<and> \<not> craftError fraud) \<and> craftError misfire"
using assms by metis

lemma voluntary_weakness_is_compatible_with_undiminished_responsibility_for_the_fault:
  fixes choice :: "'act"
    and weak mastered mitigated excused :: "'act \<Rightarrow> bool"
  assumes disorder: "weak choice"
    and power: "mastered choice"
    and loss: "(\<forall> a. mitigated a \<or> excused a \<longrightarrow> \<not> mastered a)"
  shows "(weak choice \<and> \<not> mitigated choice \<and> \<not> excused choice) \<and> \<not> ((\<forall> a. weak a \<longrightarrow> mitigated a \<or> excused a))"
using assms by blast

lemma praise_of_a_virtuous_work_depends_on_the_agents_ownership_of_that_work:
  fixes work :: "'act"
    and agent :: "'person"
    and virtuous good :: "'act \<Rightarrow> bool"
    and controls attributed praised :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes virtue: "virtuous work"
    and effect: "(\<forall> a. virtuous a \<longrightarrow> good a)"
    and mastery: "controls agent work"
    and responsibility: "(\<forall> p a. controls p a \<longrightarrow> attributed p a)"
    and judgement: "(\<forall> p a. good a \<longrightarrow> attributed p a \<longrightarrow> praised p a)"
  shows "good work \<and> attributed agent work \<and> praised agent work"
using assms by blast

end
