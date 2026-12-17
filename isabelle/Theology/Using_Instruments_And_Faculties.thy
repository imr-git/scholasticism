theory Using_Instruments_And_Faculties
  imports Moral_Use
begin

lemma the_reason_that_orders_a_means_and_the_will_that_tends_to_it_can_do_different_work:
  fixes reason will :: "'power"
    and stick task :: "'object"
    and directs pursuesAsMeans :: "'power \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes direction: "directs reason stick task"
    and tends: "pursuesAsMeans will stick task"
    and intellectual: "\<not> pursuesAsMeans reason stick task"
  shows "(directs reason stick task \<and> pursuesAsMeans will stick task) \<and> \<not> ((\<forall> p a b. directs p a b \<longrightarrow> pursuesAsMeans p a b))"
using assms by blast

lemma the_builder_can_be_principal_user_while_the_instrument_executes_the_work:
  fixes builder tool :: "'agent"
    and building :: "'work"
    and applies :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and executes isPrincipal :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes setsToWork: "applies builder tool building"
    and operation: "executes tool building"
    and agency: "(\<forall> p i x. applies p i x \<longrightarrow> executes i x \<longrightarrow> isPrincipal p x)"
    and instrument: "\<not> isPrincipal tool building"
  shows "((\<exists> i. executes i building \<and> isPrincipal builder building)) \<and> \<not> ((\<forall> x. executes x building \<longrightarrow> isPrincipal x building))"
proof -
  have h: "\<exists>i. executes i building \<and> isPrincipal builder building"
    by (rule use_belongs_principally_to_will[where appliesTo=applies and instrument=tool]; use assms in blast)
  with assms show ?thesis by blast
qed

lemma an_external_instrument_is_set_to_work_through_an_intrinsic_power:
  fixes horse eye :: "'instrument"
    and ride see :: "'work"
    and sets :: "'instrument \<Rightarrow> 'work \<Rightarrow> bool"
    and external internal :: "'instrument \<Rightarrow> bool"
    and mediates :: "'instrument \<Rightarrow> 'instrument \<Rightarrow> 'work \<Rightarrow> bool"
  assumes ridden: "external horse \<and> sets horse ride"
    and sight: "internal eye \<and> sets eye see"
    and ruleOfUse: "(\<forall> t w. external t \<longrightarrow> sets t w \<longrightarrow> (\<exists> m. internal m \<and> mediates m t w))"
  shows "((\<exists> m. internal m \<and> mediates m horse ride)) \<and> (internal eye \<and> sets eye see)"
using assms by blast

lemma damascenes_sequence_assigns_the_later_use_to_the_executive_power:
  fixes motion impulse operation :: "'event"
    and earlier :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes prompt: "earlier impulse operation"
    and application: "earlier motion operation"
    and strict: "(\<forall> a. \<not> earlier a a)"
  shows "earlier impulse operation \<and> motion \<noteq> operation"
using assms by metis

lemma voluntary_application_to_study_is_compatible_with_speculative_judgment:
  fixes will intellect :: "'power"
    and study :: "'act"
    and moves :: "'power \<Rightarrow> 'power \<Rightarrow> 'act \<Rightarrow> bool"
    and judges :: "'power \<Rightarrow> 'act \<Rightarrow> bool"
    and decidesTruth :: "'power \<Rightarrow> 'act \<Rightarrow> bool"
  assumes application: "moves will intellect study"
    and intellectual: "judges intellect study"
    and objectivity: "\<not> decidesTruth will study"
  shows "(moves will intellect study \<and> judges intellect study) \<and> \<not> ((\<forall> p q a. moves p q a \<longrightarrow> decidesTruth p a))"
using assms by blast

lemma an_animal_can_act_with_its_feet_and_horns_without_rationally_applying_them:
  fixes beast :: "'animal"
    and uses controls understands rational walks strikes :: "'animal \<Rightarrow> bool"
  assumes walk: "walks beast"
    and horns: "strikes beast"
    and instinct: "\<not> rational beast"
    and mastery: "(\<forall> x. uses x \<longrightarrow> controls x)"
    and direction: "(\<forall> x. controls x \<longrightarrow> understands x)"
    and reason: "(\<forall> x. understands x \<longrightarrow> rational x)"
  shows "(walks beast \<and> strikes beast \<and> \<not> uses beast) \<and> \<not> ((\<forall> x. walks x \<longrightarrow> uses x))"
proof -
  have necessary: "uses beast \<longrightarrow> rational beast"
    using use_requires_rational_reference[where uses=uses and controls=controls and knowsReference=understands and rational=rational and agent=beast] mastery direction reason by blast
  with assms show ?thesis by blast
qed

lemma the_better_object_of_fruition_does_not_entail_a_higher_apprehensive_requirement:
  fixes use fruit :: "'act"
    and objectRank cognitiveNeed :: "'act \<Rightarrow> nat"
  assumes endBetter: "objectRank use < objectRank fruit"
    and ordering: "cognitiveNeed fruit < cognitiveNeed use"
  shows "\<not> ((\<forall> a b. objectRank a < objectRank b \<longrightarrow> cognitiveNeed a \<le> cognitiveNeed b))"
using assms by (meson not_less)

end
