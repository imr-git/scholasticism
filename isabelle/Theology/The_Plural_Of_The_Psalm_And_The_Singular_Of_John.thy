theory The_Plural_Of_The_Psalm_And_The_Singular_Of_John
  imports Lombard_Remission_And_Visitation_Arguments The_Infants_Disposition_And_The_Loss_Of_Harmony
begin

lemma the_plural_of_psalm_fifty_yields_two_inherited_faults_only_when_two_referents_and_their_status_at_conception_are_both_established:
  fixes first second :: "'f"
    and atConception inherited :: "'f \<Rightarrow> bool"
  assumes "first \<noteq> second \<and> atConception first \<and> atConception second"
    "\<forall> f. atConception f \<longrightarrow> inherited f"
  shows "\<exists> f g. inherited f \<and> inherited g \<and> f \<noteq> g"
  using assms by metis

lemma the_plural_witnesses_in_the_psalm_and_in_matthew_do_not_by_grammatical_number_alone_establish_several_numerically_distinct_inherited_faults:
  fixes serpent gods :: "'u"
    and first second calf :: "'f"
    and plural :: "'u \<Rightarrow> bool"
    and refers :: "'u \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> plural serpent"
    "refers serpent first"
    "refers serpent second"
    "first \<noteq> second"
    "plural gods"
    "\<forall> x. refers gods x \<longleftrightarrow> x = calf"
  shows "(plural gods \<and> (\<forall> x. refers gods x \<longrightarrow> x = calf)) \<and> \<not> (\<forall> u. plural u \<longrightarrow> (\<exists> x y. refers u x \<and> refers u y \<and> x \<noteq> y))"
proof -
 note r = grammatical_number_alone_does_not_determine_the_number_of_things_signified[where serpent=serpent and gods=gods and first=first and second=second and calf=calf and plural=plural and refers=refers, OF assms]
 from r assms(5,6) show ?thesis by blast
qed

lemma opposed_inclinations_require_different_directing_habits_only_under_the_rule_about_direct_formal_inclination:
  fixes one other :: "'h"
    and inclinesFirst inclinesOpposite :: "'h \<Rightarrow> bool"
  assumes "inclinesFirst one"
    "inclinesOpposite other"
    "\<forall> h. inclinesFirst h \<longrightarrow> \<not> inclinesOpposite h"
  shows "one \<noteq> other"
  using assms by metis

lemma one_removed_restraint_can_release_two_powers_to_move_in_opposed_directions_without_being_a_form_that_directly_inclines_to_both:
  fixes one other :: "'p"
    and up down :: "'d"
    and tends released :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
    and bondGone :: "bool"
  assumes "up \<noteq> down"
    "tends one up \<and> tends other down"
    "bondGone"
    "\<forall> p d. bondGone \<longrightarrow> tends p d \<longrightarrow> released p d"
  shows "(released one up \<and> released other down) \<and> \<not> (\<forall> p q a b. released p a \<longrightarrow> released q b \<longrightarrow> a = b)"
  using assms by blast

lemma different_affected_powers_require_different_faults_if_each_power_is_the_primary_subject_of_the_fault_affecting_it:
  fixes will appetite :: "'p"
    and one other :: "'f"
    and subject :: "'f \<Rightarrow> 'p"
  assumes "will \<noteq> appetite"
    "subject one = will \<and> subject other = appetite"
  shows "one \<noteq> other"
  using assms by metis

lemma one_fever_with_one_bearer_can_affect_distinct_parts_and_so_refutes_the_inference_from_many_affected_parts_to_many_faults:
  fixes patient :: "'w"
    and first second :: "'p"
    and fever :: "'d"
    and bearer :: "'d \<Rightarrow> 'w"
    and burdens :: "'d \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bearer fever = patient"
    "burdens fever first \<and> burdens fever second"
    "first \<noteq> second"
  shows "(\<exists> d. bearer d = patient \<and> burdens d first \<and> burdens d second) \<and> \<not> (\<forall> d p q. burdens d p \<longrightarrow> burdens d q \<longrightarrow> p = q)"
  using assms by metis

lemma the_gloss_on_the_lambs_remission_distinguishes_one_common_fault_and_additional_personal_faults_under_the_scope_of_the_same_grace:
  fixes original added :: "'f"
    and common personal remitted :: "'f \<Rightarrow> bool"
  assumes "common original \<and> personal added"
    "\<forall> f. personal f \<longrightarrow> \<not> common f"
    "\<forall> f. common f \<or> personal f \<longrightarrow> remitted f"
  shows "(remitted original \<and> remitted added \<and> original \<noteq> added) \<and> \<not> (\<forall> f. remitted f \<longrightarrow> common f)"
  using assms by metis

lemma one_specific_cause_and_several_bearers_allow_one_condition_per_person_and_numerically_distinct_instances_across_persons:
  fixes a b :: "'p"
    and cause :: "'f \<Rightarrow> 'c"
    and bearer :: "'f \<Rightarrow> 'p"
    and first second :: "'f"
  assumes "a \<noteq> b"
    "bearer first = a \<and> bearer second = b"
    "cause first = cause second"
    "\<forall> x y. cause x = cause y \<longrightarrow> bearer x = bearer y \<longrightarrow> x = y"
  shows "(cause first = cause second \<and> first \<noteq> second) \<and> (\<forall> f. cause f = cause first \<longrightarrow> bearer f = a \<longrightarrow> f = first)"
  using assms by metis

end
