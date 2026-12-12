theory Material_Descent_And_The_Active_Line_Of_Generation
  imports The_Ancestral_Condition_And_The_Tithe_Of_Levi The_Living_At_The_Coming_And_The_Two_Births
begin

lemma the_genesis_gloss_would_extend_to_every_formation_from_adams_flesh_if_separation_after_exile_were_sufficient_for_inherited_fault:
  fixes formed :: "'p"
    and separatedAfterExile inherited :: "'p \<Rightarrow> bool"
  assumes "separatedAfterExile formed"
    "\<forall> p. separatedAfterExile p \<longrightarrow> inherited p"
  shows "inherited formed"
  using assms by blast

lemma a_location_that_follows_adams_fault_cannot_alone_account_for_transmission_where_the_active_line_is_absent:
  fixes formed :: "'p"
    and afterExile activeLine inherited :: "'p \<Rightarrow> bool"
  assumes "afterExile formed"
    "\<not> activeLine formed"
    "\<forall> p. inherited p \<longrightarrow> activeLine p"
  shows "(afterExile formed \<and> \<not> inherited formed) \<and> \<not> (\<forall> p. afterExile p \<longrightarrow> inherited p)"
  using assms by blast

lemma universal_disorder_of_the_available_flesh_entails_inheritance_in_the_person_formed_only_if_every_material_use_transmits_that_disorder:
  fixes flesh :: "'f"
    and child :: "'p"
    and disordered :: "'f \<Rightarrow> bool"
    and formedFrom :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and contracts :: "'p \<Rightarrow> bool"
  assumes "formedFrom child flesh"
    "\<forall> f. disordered f"
    "\<forall> p f. formedFrom p f \<longrightarrow> disordered f \<longrightarrow> contracts p"
  shows "contracts child"
  using assms by blast

lemma flesh_that_only_supplies_matter_does_not_supply_the_active_relation_required_by_the_proposed_account:
  fixes child :: "'p"
    and suppliesMatter activeLine transmits :: "'p \<Rightarrow> bool"
  assumes "suppliesMatter child"
    "\<not> activeLine child"
    "\<forall> p. transmits p \<longrightarrow> activeLine p"
  shows "(suppliesMatter child \<and> \<not> transmits child) \<and> \<not> (\<forall> p. suppliesMatter p \<longrightarrow> transmits p)"
proof -
 note r = material_derivation_alone_is_insufficient_for_transmission[where material=suppliesMatter and activeLine=activeLine and contracts=transmits and p=child, OF assms]
 from r show ?thesis by blast
qed

lemma being_in_adam_can_entail_inheritance_for_the_hypothetical_person_only_if_the_relevant_kind_of_presence_is_already_established:
  fixes person :: "'p"
    and fromFlesh inAdam inherits :: "'p \<Rightarrow> bool"
  assumes "fromFlesh person"
    "\<forall> p. fromFlesh p \<longrightarrow> inAdam p"
    "\<forall> p. inAdam p \<longrightarrow> inherits p"
  shows "inherits person"
  using assms by blast

lemma sharing_corporeal_substance_and_sharing_a_seminal_principle_are_two_distinguishable_senses_of_presence_in_an_ancestor:
  fixes ordinary formed :: "'p"
    and material seminal :: "'p \<Rightarrow> bool"
  assumes "material ordinary \<and> material formed"
    "seminal ordinary \<and> \<not> seminal formed"
  shows "(material ordinary \<and> material formed \<and> ordinary \<noteq> formed) \<and> \<not> (\<forall> p. material p \<longrightarrow> seminal p)"
  using assms by metis

lemma the_augustinian_distinction_between_levis_and_christs_ancestral_presence_supplies_a_case_of_real_descent_without_seminal_inclusion:
  fixes levi christ :: "'p"
    and lineage seminal tithed subordinate :: "'p \<Rightarrow> bool"
  assumes "lineage levi \<and> lineage christ"
    "seminal levi"
    "\<not> seminal christ"
    "\<forall> p. tithed p \<longrightarrow> seminal p"
    "\<forall> p. lineage p \<longrightarrow> seminal p \<longrightarrow> tithed p"
    "\<forall> p. tithed p \<longrightarrow> subordinate p"
  shows "(subordinate levi \<and> lineage christ \<and> \<not> seminal christ) \<and> \<not> (\<forall> p. lineage p \<longrightarrow> tithed p)"
proof -
 note r = the_levitical_tithe_and_the_priesthood_of_melchizedek_require_more_than_christs_descent_from_abraham[where levi=levi and christ=christ and lineage=lineage and seminal=seminal and tithed=tithed and subordinate=subordinate, OF assms]
 from r assms(1,3) show ?thesis by blast
qed

lemma a_hand_moved_by_an_external_source_and_human_material_formed_through_a_different_active_origin_test_the_scope_of_attribution:
  fixes hand formation :: "'e"
    and material dependsOnRelevantMover attributed :: "'e \<Rightarrow> bool"
  assumes "(material hand \<and> \<not> dependsOnRelevantMover hand) \<and> (material formation \<and> \<not> dependsOnRelevantMover formation)"
    "\<forall> e. attributed e \<longrightarrow> dependsOnRelevantMover e"
  shows "(\<not> attributed hand \<and> \<not> attributed formation) \<and> \<not> (\<forall> e. material e \<longrightarrow> attributed e)"
  using assms by blast

end
