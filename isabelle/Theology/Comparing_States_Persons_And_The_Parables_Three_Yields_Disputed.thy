theory Comparing_States_Persons_And_The_Parables_Three_Yields_Disputed
  imports Readiness_In_The_Absence_Of_Opportunity_And_The_Fixed_Past_Disputed
begin

lemma equal_merit_attributed_to_abraham_and_john_does_not_require_identity_of_their_forms_of_life:
  fixes state :: "'p \<Rightarrow> 's"
    and merit :: "'p \<Rightarrow> 'm"
    and abraham john :: "'p"
  assumes "merit abraham = merit john"
    "state abraham \<noteq> state john"
  shows "\<not> (\<forall> x y. merit x = merit y \<longrightarrow> state x = state y)"
  using assms by blast

lemma one_married_person_who_excels_a_virgin_refutes_an_unqualified_ranking_of_every_person_by_state:
  fixes married virgin :: "'p \<Rightarrow> bool"
    and betterThan :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "married first"
    "virgin second"
    "\<not> betterThan second first"
  shows "\<not> (\<forall> x y. virgin x \<longrightarrow> married y \<longrightarrow> betterThan x y)"
  using assms by blast

lemma the_common_good_comparison_requires_a_premise_that_the_two_ends_fall_under_the_same_measure:
  fixes kind :: "'g \<Rightarrow> 'k"
    and commonGood privateGood :: "'g"
    and genusOne genusTwo :: "'k"
  assumes "kind commonGood = genusOne"
    "kind privateGood = genusTwo"
    "genusOne \<noteq> genusTwo"
  shows "kind commonGood \<noteq> kind privateGood"
  using assms by metis

lemma augustines_comparative_preference_is_consistent_with_his_denial_that_marriage_is_sinful:
  fixes ends :: "'s \<Rightarrow> 'e"
    and preferred :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and preferable :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and good :: "'s \<Rightarrow> bool"
    and dedication marriage :: "'s"
  assumes "good marriage"
    "preferred (ends dedication) (ends marriage)"
    "\<forall> s t. preferred (ends s) (ends t) \<longrightarrow> preferable s t"
  shows "good marriage \<and> preferable dedication marriage"
proof
  show "good marriage" using assms(1) .
  show "preferable dedication marriage" by (rule the_comparison_of_states_depends_on_the_assigned_order_of_ends[where characteristicEnd=ends and preferredEnd=preferred, OF assms(2,3)])
qed

lemma two_people_can_share_substantial_merit_through_disposition_despite_different_acts_and_incidental_rewards:
  fixes disposition :: "'p \<Rightarrow> 'd"
    and substantial incidental :: "'p \<Rightarrow> 'r"
    and abraham john :: "'p"
  assumes "disposition abraham = disposition john"
    "\<forall> x y. disposition x = disposition y \<longrightarrow> substantial x = substantial y"
    "incidental abraham \<noteq> incidental john"
  shows "substantial abraham = substantial john \<and> incidental abraham \<noteq> incidental john"
  using assms by blast

lemma a_preference_between_states_is_consistent_with_the_reverse_order_between_two_people: "\<exists>(stateRank :: bool \<Rightarrow> nat) (personalRank :: bool \<Rightarrow> nat). stateRank True > stateRank False \<and> personalRank False > personalRank True"
  by (rule exI[where x="\<lambda>b :: bool. if b then (1::nat) else 0"], rule exI[where x="\<lambda>b :: bool. if b then (0::nat) else 1"]) simp

lemma a_rule_preferring_a_common_good_within_its_genus_does_not_forbid_preferring_a_private_good_of_another_genus: "\<exists>rank :: bool \<Rightarrow> bool \<Rightarrow> nat. (\<forall>genus. rank genus True > rank genus False) \<and> rank True False > rank False True"
  by (rule exI[where x="\<lambda>(genus :: bool) (common :: bool). (if genus then (2::nat) else 0) + (if common then 1 else 0)"]) auto

lemma cyprians_praise_of_an_illustrious_part_of_the_flock_needs_an_unrestricted_comparison_class_to_establish_absolute_supremacy:
  fixes praisedInClass greatest :: "'v \<Rightarrow> bool"
    and dedication :: "'v"
  assumes "praisedInClass dedication"
    "\<not> greatest dedication"
  shows "\<not> (\<forall> v. praisedInClass v \<longrightarrow> greatest v)"
  by (rule preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues[where firstInClass=praisedInClass and firstAbsolutely=greatest and virginity=dedication, OF assms])

lemma the_argument_from_the_hundredfold_yield_needs_a_fixed_interpretation_of_its_referent:
  fixes assigns :: "'i \<Rightarrow> 'f \<Rightarrow> 'r"
    and first second :: "'i"
    and hundredfold :: "'f"
  assumes "assigns first hundredfold \<noteq> assigns second hundredfold"
  shows "\<not> (\<forall> i j. assigns i hundredfold = assigns j hundredfold)"
  using assms by blast

lemma revelations_new_song_designates_a_particular_joy_without_ranking_every_form_of_conformity_to_christ:
  fixes singsNewSong followsChrist :: "'p \<Rightarrow> bool"
    and first other :: "'p"
  assumes "singsNewSong first"
    "followsChrist other \<and> \<not> singsNewSong other"
  shows "singsNewSong first \<and> \<not> (\<forall> p. followsChrist p \<longrightarrow> singsNewSong p)"
  using assms by blast

lemma augustines_liturgical_comparison_supplies_a_counterinstance_to_unrestricted_supremacy:
  fixes precedes higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and martyrdom virginity :: "'v"
  assumes "precedes martyrdom virginity"
    "\<forall> x y. precedes x y \<longrightarrow> higher x y"
  shows "\<not> (\<forall> x. \<not> higher x virginity)"
  using assms by blast

lemma cyprians_comparison_with_married_and_widowed_chastity_is_satisfied_without_deciding_every_other_precedence:
  fixes higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and virginity widowhood marriage other :: "'v"
  assumes "higher virginity widowhood \<and> higher virginity marriage"
    "higher other virginity"
  shows "(higher virginity widowhood \<and> higher virginity marriage) \<and> \<not> (\<forall> v. \<not> higher v virginity)"
  using assms by blast

datatype parable_yield = Yield_Thirty | Yield_Sixty | Yield_Hundred
datatype yield_referent = Yield_Married | Yield_Widowed | Yield_Virgins | Yield_Martyrs
fun jerome_yield :: "parable_yield \<Rightarrow> yield_referent" where
  "jerome_yield Yield_Thirty = Yield_Married"
| "jerome_yield Yield_Sixty = Yield_Widowed"
| "jerome_yield Yield_Hundred = Yield_Virgins"
fun augustine_yield :: "parable_yield \<Rightarrow> yield_referent" where
  "augustine_yield Yield_Thirty = Yield_Married"
| "augustine_yield Yield_Sixty = Yield_Virgins"
| "augustine_yield Yield_Hundred = Yield_Martyrs"

lemma jerome_and_augustine_agree_on_the_thirtyfold_yield_and_give_different_readings_of_sixty_and_a_hundred: "(\<forall>y. jerome_yield y = augustine_yield y \<longleftrightarrow> y = Yield_Thirty) \<and> jerome_yield Yield_Hundred = Yield_Virgins \<and> augustine_yield Yield_Sixty = Yield_Virgins \<and> augustine_yield Yield_Hundred = Yield_Martyrs"
proof -
  have agreement: "jerome_yield y = augustine_yield y \<longleftrightarrow> y = Yield_Thirty" for y by (cases y) auto
  show ?thesis using agreement by simp
qed

lemma following_christ_in_an_additional_respect_does_not_establish_greater_closeness_in_every_respect:
  fixes moreRespects closerInMind :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "moreRespects first second"
    "\<not> closerInMind first second"
  shows "\<not> (\<forall> x y. moreRespects x y \<longrightarrow> closerInMind x y)"
  using assms by blast

end
