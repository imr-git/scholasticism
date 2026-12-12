theory Aquinas_OneWorldByTheOrderOfItsParts
  imports Aquinas_TheGoodOfAWholeAndTheInequalityOfItsMembers
begin

lemma augustines_account_of_intelligible_reasons_does_not_identify_a_possible_order_with_the_order_actually_chosen:
  fixes alternative :: "'kind"
    and willed performed possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. willed w \<longrightarrow> performed w"
    "\<forall> w. performed w \<longrightarrow> possible w"
    "possible alternative"
    "\<not> willed alternative"
    "\<forall> w. performed w \<longrightarrow> willed w"
  shows "(\<exists> w. possible w \<and> \<not> willed w) \<and> \<not> performed alternative"
  using an_unperformed_possible_work_separates_absolute_power_from_the_execution_of_an_actual_command[where alternative=alternative and willed=willed and performed=performed and possible=possible] assms by blast

lemma a_ranking_of_worlds_by_number_alone_makes_multiple_worlds_preferable_if_the_larger_number_must_be_chosen:
  fixes available chosen :: "nat \<Rightarrow> bool"
    and better :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "available 2"
    "better 2 1"
    "\<forall> n k. available k \<longrightarrow> better k n \<longrightarrow> \<not> chosen n"
  shows "\<not> chosen 1 \<and> (\<exists> k. available k \<and> better k 1)"
  using assms by blast

lemma the_form_of_this_world_would_admit_a_second_instance_if_the_required_extra_matter_were_available:
  fixes here there :: "'kind"
    and instanceIn :: "'kind \<Rightarrow> 'person"
    and basis :: "'person \<Rightarrow> 'kind"
    and suitable :: "'kind \<Rightarrow> bool"
  assumes "suitable here \<and> suitable there"
    "here \<noteq> there"
    "\<forall> m. suitable m \<longrightarrow> basis (instanceIn m) = m"
  shows "instanceIn here \<noteq> instanceIn there \<and> (\<exists> a b. a \<noteq> b \<and> basis a = here \<and> basis b = there)"
  using assms by metis

lemma johns_singular_world_names_what_was_made_through_the_word_while_its_lovers_supply_the_subject_of_nonrecognition:
  fixes star lover :: "'person"
    and belongsToCreation lovesWorld refusesWord :: "'person \<Rightarrow> bool"
  assumes "belongsToCreation star \<and> \<not> refusesWord star"
    "belongsToCreation lover \<and> lovesWorld lover"
    "\<forall> p. lovesWorld p \<longrightarrow> refusesWord p"
  shows "(belongsToCreation star \<and> refusesWord lover) \<and> \<not> (\<forall> x. belongsToCreation x \<longrightarrow> refusesWord x)"
  using assms by blast

lemma the_common_order_to_one_end_places_each_creature_in_the_same_world_as_a_chosen_member:
  fixes chosen :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and worldOf :: "'person \<Rightarrow> 'kind"
    and ordered :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "creature chosen"
    "\<forall> x y. creature x \<longrightarrow> creature y \<longrightarrow> ordered x y"
    "\<forall> x y. ordered x y \<longrightarrow> worldOf x = worldOf y"
  shows "(\<exists> w. \<forall> x. creature x \<longrightarrow> worldOf x = w) \<and> \<not> (\<exists> a b. creature a \<and> creature b \<and> worldOf a \<noteq> worldOf b)"
  using an_ordered_totality_is_one_world[where created=creature and worldOf=worldOf and orderedTogether=ordered] assms by metis

lemma mechanical_necessity_in_the_atomists_account_can_coexist_with_the_absence_of_an_intended_order:
  fixes vortex :: "'kind"
    and followsNecessarily :: "'kind \<Rightarrow> bool"
    and intends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "followsNecessarily vortex"
    "\<not> (\<exists> a. intends a vortex)"
  shows "(followsNecessarily vortex \<and> (\<forall> a. \<not> intends a vortex)) \<and> \<not> (\<forall> x. followsNecessarily x \<longrightarrow> (\<exists> a. intends a x))"
  using assms by blast

lemma one_complete_system_cannot_decompose_into_mutually_unrelated_domains_if_its_parts_are_coordinated_across_them:
  fixes first second :: "'person"
    and governorOf :: "'person \<Rightarrow> 'kind"
    and linked :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "linked first second"
    "\<forall> x y. governorOf x \<noteq> governorOf y \<longrightarrow> \<not> linked x y"
  shows "governorOf first = governorOf second \<and> \<not> (linked first second \<and> governorOf first \<noteq> governorOf second)"
  using assms by blast

lemma platos_all_inclusive_exemplar_leaves_no_companion_outside_the_copy_of_the_whole:
  fixes total :: "'kind"
    and visible :: "'kind \<Rightarrow> bool"
    and contained :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. visible x \<longrightarrow> contained total x"
    "visible total"
  shows "contained total total \<and> \<not> (\<exists> other. visible other \<and> \<not> contained total other)"
  using assms by blast

lemma merely_preferring_each_larger_number_of_worlds_supplies_no_greatest_finite_number_as_an_end:
  fixes better :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> n. better (n + 1) n"
  shows "(\<forall> n. \<exists> m. n < m \<and> better m n) \<and> \<not> (\<exists> n. \<forall> m. \<not> better m n)"
  proof -
    have inc: "\<exists>m. n < m \<and> better m n" for n using assms[rule_format,of n] by (intro exI[of _ "n+1"]; simp)
    show ?thesis using inc by blast
  qed

lemma if_every_piece_of_matter_belongs_to_this_world_no_disjoint_material_world_has_a_constituent:
  fixes thisWorld :: "'kind"
    and material :: "'person \<Rightarrow> bool"
    and inWorld :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and separateWorld :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. material p \<longrightarrow> inWorld p thisWorld"
    "\<forall> w. separateWorld w \<longrightarrow> (\<exists> p. material p \<and> inWorld p w \<and> \<not> inWorld p thisWorld)"
  shows "\<not> (\<exists> w. separateWorld w)"
  using assms by blast

lemma newtons_distinct_planetary_attractors_can_belong_to_one_system_under_a_shared_law:
  fixes sample earth other :: "'kind"
    and attracts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and systemOf :: "'kind \<Rightarrow> 'kind"
  assumes "attracts earth sample \<and> attracts other sample"
    "earth \<noteq> other"
    "systemOf earth = systemOf other"
  shows "(systemOf earth = systemOf other \<and> (\<exists> a b. a \<noteq> b \<and> attracts a sample \<and> attracts b sample)) \<and> \<not> (\<forall> a. attracts a sample \<longrightarrow> a = earth)"
  using assms by metis

end
