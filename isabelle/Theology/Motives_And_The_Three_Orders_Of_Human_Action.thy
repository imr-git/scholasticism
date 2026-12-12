theory Motives_And_The_Three_Orders_Of_Human_Action
  imports Lombard_Counting_Faults_And_Final_Impenitence_Arguments The_Formal_Object_Of_Fault_And_Gregorys_Division_Of_Vices
begin

lemma deriving_specific_difference_from_the_cause_of_being_requires_that_the_cause_fix_one_species:
  fixes x y :: "'a"
    and causeOf :: "'a \<Rightarrow> 'c"
    and kind :: "'a \<Rightarrow> 'k"
    and classFrom :: "'c \<Rightarrow> 'k"
  assumes "\<forall> a. kind a = classFrom (causeOf a)"
    "kind x \<noteq> kind y"
  shows "causeOf x \<noteq> causeOf y"
  using assms by metis

lemma openness_of_one_active_power_to_two_incompatible_ends_excludes_its_determining_the_end_without_further_direction:
  fixes x y :: "'a"
    and powerOf :: "'a \<Rightarrow> 'p"
    and endOf :: "'a \<Rightarrow> 'g"
  assumes "powerOf x = powerOf y"
    "endOf x \<noteq> endOf y"
  shows "\<not> (\<exists>f. \<forall> a. endOf a = f (powerOf a))"
  using assms by metis

lemma an_a_fortiori_inference_from_the_matter_of_a_sin_to_its_other_causes_requires_a_comparison_of_their_specifying_power:
  fixes objectCause other :: "'c"
    and determinesKind :: "'c \<Rightarrow> bool"
    and atLeastAsSpecific :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "determinesKind objectCause"
    "atLeastAsSpecific other objectCause"
    "\<forall> x y. atLeastAsSpecific x y \<longrightarrow> determinesKind y \<longrightarrow> determinesKind x"
  shows "determinesKind other"
  using assms by blast

lemma the_same_object_can_be_the_matter_of_an_outward_deed_and_the_end_that_specifies_the_inward_choice:
  fixes act :: "'a"
    and matterAbout endWilled :: "'a \<Rightarrow> 'o"
    and classify :: "'o \<Rightarrow> 'k"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "matterAbout act = endWilled act"
    "\<forall> a. kind a = classify (endWilled a)"
  shows "kind act = classify (matterAbout act)"
  using assms by metis

lemma augustines_vineyard_distinguishes_wrongful_fear_and_desire_without_counting_every_instance_of_fear_as_a_source_of_mortal_fault:
  fixes reverence :: "'a"
    and fault mortal fears wrongfulFear wrongfulDesire :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> wrongfulFear a \<or> wrongfulDesire a"
    "\<forall> a. mortal a \<longrightarrow> fault a"
    "fears reverence \<and> \<not> wrongfulFear reverence"
    "\<not> wrongfulDesire reverence"
  shows "(fears reverence \<and> \<not> mortal reverence) \<and> \<not> (\<forall> a. fears a \<longrightarrow> mortal a)"
proof -
  have division: "\<forall>a. mortal a \<longrightarrow> wrongfulFear a \<or> wrongfulDesire a" using assms(1,2) by blast
  from the_psalmic_division_of_mortal_faults_leaves_room_for_a_rightly_ordered_fear[where reverence=reverence and mortal=mortal and fears=fears and wrongfulFear=wrongfulFear and wrongfulDesire=wrongfulDesire, OF division assms(3,4)] show ?thesis .
qed

lemma a_division_that_lists_motives_can_cover_every_fault_while_one_of_its_members_still_contains_more_than_one_species:
  fixes theft abandonment :: "'a"
    and fear desire :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "\<forall> a. fear a \<or> desire a"
    "fear theft \<and> fear abandonment"
    "kind theft \<noteq> kind abandonment"
  shows "(\<forall> a. fear a \<or> desire a) \<and> \<not> (\<forall> x y. fear x \<longrightarrow> fear y \<longrightarrow> kind x = kind y)"
  using assms by blast

lemma a_common_root_of_distinct_faults_refutes_classification_by_that_root_alone:
  fixes x y :: "'a"
    and rootCause :: "'c"
    and rootOf :: "'a \<Rightarrow> 'c"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "\<forall> a. rootOf a = rootCause"
    "kind x \<noteq> kind y"
  shows "\<not> (\<forall> u v. rootOf u = rootOf v \<longrightarrow> kind u = kind v)"
  using assms by metis

lemma theft_and_abandoning_an_entrusted_flock_can_issue_from_one_fear_without_sharing_the_intended_object:
  fixes theft abandonment :: "'a"
    and motive :: "'a \<Rightarrow> 'c"
    and objectOf :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "motive theft = motive abandonment"
    "objectOf theft \<noteq> objectOf abandonment"
    "\<forall> x y. kind x = kind y \<longrightarrow> objectOf x = objectOf y"
  shows "\<not> (\<forall> x y. motive x = motive y \<longrightarrow> kind x = kind y)"
proof -
  have d: "kind theft \<noteq> kind abandonment" using assms(2,3) by blast
  from one_efficient_motive_can_issue_in_different_kinds[where motive=motive and species=kind and x=theft and y=abandonment, OF assms(1) d] show ?thesis .
qed

lemma being_generally_against_divine_law_cannot_by_itself_pick_out_a_proper_subclass_of_faults:
  fixes fault againstLaw :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> againstLaw a"
  shows "\<not> (\<exists> a. fault a \<and> \<not> againstLaw a)"
  using assms by blast

lemma the_common_opposition_to_divine_law_and_the_wrong_against_what_is_due_to_god_alone_have_different_extensions:
  fixes injustice blasphemy :: "'a"
    and againstLaw owedToGodAlone :: "'a \<Rightarrow> bool"
  assumes "againstLaw injustice \<and> \<not> owedToGodAlone injustice"
    "owedToGodAlone blasphemy"
    "\<forall> a. owedToGodAlone a \<longrightarrow> againstLaw a"
  shows "(owedToGodAlone blasphemy \<and> againstLaw blasphemy) \<and> \<not> (\<forall> a. againstLaw a \<longrightarrow> owedToGodAlone a)"
  using assms by blast

lemma a_wrong_to_a_neighbor_defeats_pairwise_exclusion_if_the_three_orders_are_taken_in_their_full_extensions:
  fixes injustice :: "'a"
    and neighbor self divine :: "'a \<Rightarrow> bool"
  assumes "neighbor injustice"
    "\<forall> a. neighbor a \<longrightarrow> self a \<and> divine a"
  shows "(neighbor injustice \<and> self injustice \<and> divine injustice) \<and> \<not> (\<forall> a. neighbor a \<longrightarrow> \<not> divine a)"
  using assms by blast

lemma extracting_the_excess_of_the_larger_order_over_the_smaller_yields_a_class_disjoint_from_the_smaller:
  fixes special :: "'a"
    and inner outer :: "'a \<Rightarrow> bool"
  assumes "outer special \<and> \<not> inner special"
  shows "(\<exists> a. outer a \<and> \<not> inner a) \<and> \<not> (\<exists> a. inner a \<and> outer a \<and> \<not> inner a)"
  using assms by blast

lemma the_inference_from_externality_to_absence_of_a_specific_difference_requires_treating_everything_external_to_the_agent_as_external_to_the_act:
  fixes neighbor :: "'o"
    and outsideAgent outsideAct givesKind :: "'o \<Rightarrow> bool"
  assumes "outsideAgent neighbor"
    "\<forall> u. outsideAgent u \<longrightarrow> outsideAct u"
    "\<forall> u. outsideAct u \<longrightarrow> \<not> givesKind u"
  shows "\<not> givesKind neighbor"
  using assms by blast

lemma an_object_external_to_the_agent_can_differentiate_the_act_through_the_debt_it_involves:
  fixes unbelief injustice :: "'a"
    and outsideAgent :: "'a \<Rightarrow> bool"
    and debt :: "'a \<Rightarrow> 'd"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "outsideAgent unbelief \<and> outsideAgent injustice"
    "debt unbelief \<noteq> debt injustice"
    "\<forall> x y. kind x = kind y \<longrightarrow> debt x = debt y"
  shows "(outsideAgent unbelief \<and> outsideAgent injustice) \<and> kind unbelief \<noteq> kind injustice"
proof -
  note d = different_debts_distinguish_disordered_objects[where orderViolated=debt and objectKind=kind and unbelief=unbelief and injustice=injustice, OF assms(2,3)]
  from assms(1) d show ?thesis by (rule conjI)
qed

lemma the_three_addresses_of_wrong_distinguish_injustice_from_a_self_directed_fault_and_from_a_wrong_in_worship:
  fixes injustice gluttony sacrilege :: "'a"
    and neighbor self divine :: "'o"
    and address :: "'a \<Rightarrow> 'o"
  assumes "address injustice = neighbor \<and> address gluttony = self \<and> address sacrilege = divine"
    "neighbor \<noteq> self \<and> self \<noteq> divine \<and> neighbor \<noteq> divine"
  shows "injustice \<noteq> gluttony \<and> gluttony \<noteq> sacrilege \<and> injustice \<noteq> sacrilege"
  using assms by metis

lemma social_obligations_fall_under_reason_and_reason_under_divine_rule_with_a_distinct_witness_to_each_proper_inclusion:
  fixes selfCase faithCase :: "'a"
    and social rational divine :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. social a \<longrightarrow> rational a"
    "\<forall> a. rational a \<longrightarrow> divine a"
    "rational selfCase \<and> \<not> social selfCase"
    "divine faithCase \<and> \<not> rational faithCase"
  shows "(\<forall> a. social a \<longrightarrow> divine a) \<and> \<not> (\<forall> a. rational a \<longrightarrow> social a) \<and> \<not> (\<forall> a. divine a \<longrightarrow> rational a) \<and> selfCase \<noteq> faithCase"
  using assms by metis

end
