theory A_Contemplative_Act_And_The_Love_That_Moves_Its_Exercise
  imports Moral_Intellectual_Virtues Precedence_Of_The_Two_Lives The_Grammarians_Error_And_The_Believers_Assent
begin

lemma an_actual_consideration_of_truth_can_be_an_operation_without_an_exterior_product:
  fixes inner outer :: "'a \<Rightarrow> bool"
  assumes thinking: "inner inquiry" and noProduct: "\<not> outer inquiry"
  shows "(inner inquiry \<or> outer inquiry) \<and> \<not> (\<forall>a. (inner a \<or> outer a) \<longrightarrow> outer a)"
  using thinking noProduct by blast

lemma retaining_science_on_two_occasions_does_not_guarantee_its_actual_exercise_on_both:
  fixes knows capable wills considers :: "'t \<Rightarrow> bool"
  assumes both: "knows idle \<and> knows active" and capacity: "\<forall>t. knows t \<longrightarrow> capable t"
    and use: "\<forall>t. considers t \<longrightarrow> wills t" and rest: "\<not> wills idle" and engaged: "considers active"
  shows "(capable idle \<and> \<not> considers idle) \<and> (capable active \<and> wills active) \<and>
    idle \<noteq> active \<and> \<not> (\<forall>t. capable t \<longrightarrow> considers t)"
proof -
  have sci: "knows idle" using both by simp
  have unused: "capable idle \<and> \<not> considers idle"
    by (rule speculative_virtue_supplies_capacity_for_truth[where knows=knows and canConsider=capable and willsToConsider=wills and considering=considers and scholar=idle, OF sci capacity use rest])
  show ?thesis using unused engaged both capacity use by blast
qed

lemma charity_can_order_contemplation_of_a_natural_object_without_making_that_object_beatitude:
  fixes objectOf :: "'a \<Rightarrow> 'o" and fromLove merit genuineBeginning :: "'a \<Rightarrow> bool"
  assumes different: "nature \<noteq> God" and considers: "objectOf act = nature" and love: "fromLove act"
    and root: "\<forall>a. fromLove a \<longrightarrow> merit a" and likeness: "genuineBeginning act"
  shows "(merit act \<and> genuineBeginning act) \<and> objectOf act \<noteq> God \<and> \<not> (\<forall>a. merit a \<longrightarrow> objectOf a = God)"
  using different considers love root likeness by blast

lemma gregorys_comparison_allows_a_minister_to_exercise_greater_charity_than_a_contemplative:
  fixes kind :: "'p \<Rightarrow> 'k" and higher :: "'k \<Rightarrow> 'k \<Rightarrow> bool" and love merit :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes rank: "higher (kind thinker) (kind minister)" and service: "love minister thinker"
    and root: "\<forall>p q. love p q \<longrightarrow> merit p q" and asymmetric: "\<forall>p q. merit p q \<longrightarrow> \<not> merit q p"
  shows "(higher (kind thinker) (kind minister) \<and> merit minister thinker) \<and>
    \<not> (\<forall>p q. higher (kind p) (kind q) \<longrightarrow> merit p q)"
proof -
  have result: "higher (kind thinker) (kind minister) \<and> merit minister thinker"
    by (rule comparison_by_kind_does_not_determine_each_individuals_merit[where kind=kind and higherKind=higher and greaterCharity=love and greaterMerit=merit and minister=minister and contemplative=thinker, OF rank service root])
  then show ?thesis using asymmetric by blast
qed

lemma calling_science_a_virtue_for_truth_is_consistent_with_excluding_it_under_the_appetitive_criterion:
  fixes knows reaches goodExercise goodAgent :: "'p \<Rightarrow> bool"
  assumes truth: "\<forall>p. knows p \<longrightarrow> reaches p" and endRule: "\<forall>p. reaches p \<longrightarrow> goodExercise p"
    and science: "knows badScholar" and bad: "\<not> goodAgent badScholar"
  shows "(\<forall>p. knows p \<longrightarrow> goodExercise p) \<and> \<not> (\<forall>p. knows p \<longrightarrow> goodAgent p) \<and>
    \<not> (\<forall>p. goodExercise p \<longrightarrow> goodAgent p)"
proof -
  have distinct: "(\<forall>p. knows p \<longrightarrow> goodExercise p) \<and> goodExercise badScholar \<and> \<not> (\<forall>p. goodExercise p \<longrightarrow> goodAgent p)"
    by (rule truth_can_be_the_good_of_intellect_without_making_every_knower_a_good_person[where knows=knows and reachesEnd=reaches and goodExercise=goodExercise and goodPerson=goodAgent and unjustKnower=badScholar, OF truth endRule science bad])
  then show ?thesis using science bad by blast
qed

lemma an_intellectual_virtue_for_necessary_truth_supplies_a_speculative_instance:
  fixes virtue necessary speculative :: "'h \<Rightarrow> bool"
  assumes instance_: "\<exists>h. virtue h \<and> necessary h" and field: "\<forall>h. necessary h \<longrightarrow> speculative h"
  shows "\<exists>h. speculative h \<and> virtue h"
  using instance_ field by blast

end
