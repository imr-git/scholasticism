theory Judgment_Preference_And_Practical_Ends
  imports Moral_Choice
begin

lemma the_wills_movement_retains_its_subject_when_reason_orders_its_object:
  fixes choice courage :: "'act"
    and chosen pursues ordered appetitive rationalForm :: "'act \<Rightarrow> bool"
    and elicits orders :: "'power \<Rightarrow> 'act \<Rightarrow> bool"
    and will reason fortitude charity :: "'power"
  assumes elements: "(\<forall> a. chosen a \<longrightarrow> pursues a \<and> ordered a)"
    and movement: "(\<forall> a. pursues a \<longrightarrow> appetitive a)"
    and formFromOrder: "(\<forall> a. ordered a \<longrightarrow> rationalForm a)"
    and decision: "chosen choice"
    and seat: "(\<forall> a. appetitive a \<longrightarrow> elicits will a)"
    and ruleOfReason: "(\<forall> a. rationalForm a \<longrightarrow> orders reason a)"
    and bravery: "elicits fortitude courage"
    and motive: "orders charity courage"
    and different: "fortitude \<noteq> charity"
  shows "(elicits will choice \<and> orders reason choice) \<and> \<not> ((\<forall> u v a. elicits u a \<longrightarrow> orders v a \<longrightarrow> u = v))"
proof -
  have pair: "appetitive choice \<and> rationalForm choice" by (rule choice_is_appetite_informed_by_reason[where chosen=chosen and movesToGood=pursues and orderedByJudgment=ordered, OF elements movement formFromOrder decision])
  with seat ruleOfReason bravery motive different show ?thesis by blast
qed

lemma a_judgment_can_conclude_comparison_and_precede_the_choice_it_explains:
  fixes comparison verdict decision :: "'act"
    and precedesAct :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and objectOf :: "'act \<Rightarrow> 'good"
  assumes deliberation: "precedesAct comparison verdict"
    and follows: "precedesAct verdict decision"
    and transitive: "(\<forall> a b c. precedesAct a b \<longrightarrow> precedesAct b c \<longrightarrow> precedesAct a c)"
    and irreflexive: "(\<forall> a. \<not> precedesAct a a)"
    and sameGood: "objectOf verdict = objectOf decision"
  shows "comparison \<noteq> decision \<and> verdict \<noteq> decision \<and> \<not> ((\<forall> a b. objectOf a = objectOf b \<longrightarrow> a = b))"
using assms by metis

lemma ignorance_about_the_eligible_good_can_account_for_a_misdirected_choice:
  fixes agent :: "'person"
    and judged picked fitting :: "'person \<Rightarrow> 'good"
    and knowsWhat :: "'person \<Rightarrow> bool"
  assumes mistake: "judged agent \<noteq> fitting agent"
    and follows: "picked agent = judged agent"
    and knowledge: "(\<forall> x. knowsWhat x \<longrightarrow> judged x = fitting x)"
  shows "\<not> knowsWhat agent \<and> picked agent \<noteq> fitting agent \<and> picked agent = judged agent"
using assms by metis

lemma preferring_one_herb_in_behavior_need_not_require_two_appetitively_open_options:
  fixes sheep :: "'agent"
    and one other :: "'food"
    and chooses animal :: "'agent \<Rightarrow> bool"
    and openTo sees eats refuses :: "'agent \<Rightarrow> 'food \<Rightarrow> bool"
    and forEnd voluntary :: "'agent \<Rightarrow> bool"
  assumes many: "(\<forall> a. chooses a \<longrightarrow> (\<exists> x y. openTo a x \<and> openTo a y \<and> x \<noteq> y))"
    and fixed: "(\<forall> a x y. animal a \<longrightarrow> openTo a x \<longrightarrow> openTo a y \<longrightarrow> x = y)"
    and brute: "animal sheep"
    and grass: "sees sheep one \<and> sees sheep other \<and> one \<noteq> other"
    and behavior: "eats sheep one \<and> refuses sheep other"
    and appetite: "forEnd sheep \<and> voluntary sheep"
  shows "((\<exists> x y. sees sheep x \<and> sees sheep y \<and> x \<noteq> y \<and> eats sheep x \<and> refuses sheep y)) \<and> forEnd sheep \<and> voluntary sheep \<and> \<not> chooses sheep"
proof -
  have no: "\<not> chooses sheep" by (rule determination_to_one_excludes_choice[where available=openTo and beast=animal, OF many fixed brute])
  with grass behavior appetite show ?thesis by blast
qed

datatype fork_road = First_Road | Second_Road | Third_Road

fun remaining_road :: "bool \<Rightarrow> bool \<Rightarrow> fork_road" where
  "remaining_road first_open second_open =
     (if first_open then First_Road else if second_open then Second_Road else Third_Road)"

lemma the_third_road_can_result_from_inference_or_a_fixed_response:
  fixes track :: fork_road
  assumes "track \<noteq> First_Road" and "track \<noteq> Second_Road"
  shows "track = Third_Road \<and> remaining_road False False = track"
  using assms by (cases track) auto

lemma the_directing_art_can_explain_order_in_a_subject_that_lacks_deliberation:
  fixes clock animal :: "'subject"
    and maker divine :: "'director"
    and directs :: "'director \<Rightarrow> 'subject \<Rightarrow> bool"
    and rationalSource :: "'director \<Rightarrow> bool"
    and ordered deliberates :: "'subject \<Rightarrow> bool"
  assumes transmission: "(\<forall> d s. rationalSource d \<longrightarrow> directs d s \<longrightarrow> ordered s)"
    and art: "rationalSource maker \<and> directs maker clock"
    and nature: "rationalSource divine \<and> directs divine animal"
    and mechanical: "\<not> deliberates clock"
  shows "ordered clock \<and> ordered animal \<and> \<not> ((\<forall> s. ordered s \<longrightarrow> deliberates s))"
using assms by blast

lemma health_as_a_medical_principle_can_be_considered_in_a_further_practical_inquiry:
  fixes medicine care :: "'inquiry"
    and health lastEnd :: "'good"
    and chosen conclusion given eligible :: "'inquiry \<Rightarrow> 'good \<Rightarrow> bool"
  assumes decision: "(\<forall> r g. chosen r g \<longrightarrow> conclusion r g)"
    and start: "(\<forall> r g. given r g \<longrightarrow> \<not> conclusion r g)"
    and medicalEnd: "given medicine health"
    and another: "eligible care health"
    and further: "(\<forall> r g. given r g \<longrightarrow> \<not> eligible r g)"
    and ultimate: "(\<forall> r. given r lastEnd)"
  shows "(\<not> chosen medicine health \<and> eligible care health \<and> medicine \<noteq> care) \<and> ((\<forall> r. \<not> chosen r lastEnd))"
proof -
  have no: "\<not> chosen medicine health" by (rule an_end_as_principle_is_not_chosen[where conclusion=conclusion and presupposed=given, OF decision start medicalEnd])
  with decision start another further ultimate medicalEnd show ?thesis by metis
qed

lemma the_proper_ends_of_virtues_can_be_eligible_in_relation_to_happiness:
  fixes one other happiness :: "'good"
    and proper ultimate eligible :: "'good \<Rightarrow> bool"
    and toward :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes ends: "proper one \<and> proper other"
    and distinct: "one \<noteq> other"
    and order: "(\<forall> g. proper g \<longrightarrow> toward g happiness)"
    and deliberable: "(\<forall> g. proper g \<longrightarrow> toward g happiness \<longrightarrow> eligible g)"
    and last: "(\<forall> g. ultimate g \<longleftrightarrow> g = happiness)"
  shows "((\<exists> x y. eligible x \<and> eligible y \<and> x \<noteq> y \<and> toward x happiness \<and> toward y happiness)) \<and> ((\<forall> x y. ultimate x \<longrightarrow> ultimate y \<longrightarrow> x = y))"
using assms by metis

end
