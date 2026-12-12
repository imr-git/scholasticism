theory Resolving_To_The_First_Executable_Act
  imports Moral_Counsel
begin

lemma what_comes_first_in_inquiry_can_come_last_in_the_order_of_execution:
  fixes first middle endGood :: "'stage"
    and needed execution deliberation :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes one: "needed first middle"
    and two: "needed middle endGood"
    and causal: "(\<forall> x y. needed x y \<longrightarrow> execution x y)"
    and reverseOrder: "(\<forall> x y. needed x y \<longrightarrow> deliberation y x)"
    and etrans: "(\<forall> x y z. execution x y \<longrightarrow> execution y z \<longrightarrow> execution x z)"
    and dtrans: "(\<forall> x y z. deliberation x y \<longrightarrow> deliberation y z \<longrightarrow> deliberation x z)"
    and asymmetry: "(\<forall> x y. execution x y \<longrightarrow> \<not> execution y x)"
  shows "(execution first endGood \<and> deliberation endGood first) \<and> \<not> ((\<forall> x y. deliberation x y \<longrightarrow> execution x y))"
proof -
  have h: "(execution first middle \<and> execution middle endGood) \<and> (deliberation endGood middle \<and> deliberation middle first)" by (rule counsel_resolves_from_end_to_means[where requiredFor=needed, OF one two causal reverseOrder])
  with etrans dtrans asymmetry show ?thesis by metis
qed

lemma reversing_a_finite_plan_starts_at_the_end_and_finishes_at_the_first_step:
  fixes first goal :: "'step" and middle :: "'step list"
  shows "rev ((first # middle) @ [goal]) = goal # (rev middle @ [first])"
  by simp

lemma the_feasibility_of_a_step_is_a_practical_question_only_under_a_relevant_end:
  fixes irrelevant candidate :: "'act"
    and canDo suitable assess :: "'act \<Rightarrow> bool"
  assumes idle: "canDo irrelevant \<and> \<not> suitable irrelevant"
    and directed: "(\<forall> a. assess a \<longrightarrow> suitable a)"
    and underInquiry: "assess candidate"
  shows "(canDo irrelevant \<and> \<not> assess irrelevant) \<and> suitable candidate \<and> \<not> ((\<forall> a. canDo a \<longrightarrow> assess a))"
using assms by blast

lemma a_completed_deliberation_can_leave_its_own_end_and_borrowed_premises_unexamined:
  fixes endGood bread divineRule nutrition :: "'matter"
    and assumed settledHere :: "'matter \<Rightarrow> bool"
    and reached doable last firstAct :: "'act \<Rightarrow> bool"
  assumes starting: "assumed endGood \<and> assumed bread \<and> assumed divineRule \<and> assumed nutrition"
    and role: "(\<forall> m. assumed m \<longrightarrow> \<not> settledHere m)"
    and completion: "(\<exists> a. reached a \<and> doable a)"
    and stop: "(\<forall> a. reached a \<longrightarrow> doable a \<longrightarrow> last a)"
    and execute: "(\<forall> a. last a \<longrightarrow> doable a \<longrightarrow> firstAct a)"
  shows "((\<exists> a. last a \<and> firstAct a)) \<and> \<not> settledHere endGood \<and> \<not> settledHere bread \<and> \<not> settledHere divineRule \<and> \<not> settledHere nutrition"
proof -
  have h: "\<exists> a. last a \<and> firstAct a" by (rule counsel_stops_at_the_first_doable_act[where immediatelyDoable=doable and inquiryReaches=reached, OF completion stop execute])
  with starting role show ?thesis by blast
qed

lemma an_open_supply_of_further_particulars_leaves_every_completed_initial_segment_finite:
  fixes completed :: nat
  shows "length [0..<completed] = completed \<and> \<not> (completed \<in> set [0..<completed]) \<and> completed \<in> set [0..<Suc completed]"
  by simp

lemma a_possible_impediment_and_a_contingent_fact_need_not_keep_counsel_open:
  fixes now later :: "'moment"
    and sits blocked :: "'moment \<Rightarrow> bool"
    and investigateRemoval :: "'moment \<Rightarrow> bool"
  assumes posture: "sits now \<and> \<not> sits later"
    and obstacle: "\<not> blocked now \<and> blocked later"
    and pertinence: "(\<forall> t. investigateRemoval t \<longrightarrow> blocked t)"
  shows "(sits now \<and> \<not> ((\<forall> t. sits t))) \<and> (((\<exists> t. blocked t)) \<and> \<not> investigateRemoval now)"
using assms by blast

end
