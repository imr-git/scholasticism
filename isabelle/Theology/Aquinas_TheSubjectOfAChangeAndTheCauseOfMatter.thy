theory Aquinas_TheSubjectOfAChangeAndTheCauseOfMatter
  imports Aquinas_ParticipatedBeingAndTheNecessityOfItsCause
begin

lemma applying_the_subject_requirement_of_natural_change_to_every_production_would_exclude_prime_matter:
  fixes matter :: "'kind"
    and made :: "'kind \<Rightarrow> bool"
    and underlies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. made x \<longrightarrow> (\<exists> s. underlies s x)"
    "\<forall> s. \<not> underlies s matter"
  shows "\<not> made matter \<and> \<not> (\<exists> x. x = matter \<and> made x)"
  using assms by blast

lemma the_opposition_of_active_and_passive_principles_does_not_itself_state_that_neither_depends_on_the_other:
  fixes god matter :: "'kind"
    and opposed causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "opposed god matter"
    "\<forall> x y. opposed x y \<longrightarrow> opposed y x"
    "\<forall> x y. opposed x y \<longrightarrow> \<not> causes x y"
  shows "\<not> causes god matter \<and> \<not> causes matter god"
  using assms by blast

lemma the_argument_from_actual_agency_excludes_an_independently_actual_piece_of_pure_potency:
  fixes primeMatter :: "'kind"
    and madeOnItsOwn actualOnItsOwn purePotency :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. madeOnItsOwn x \<longrightarrow> actualOnItsOwn x"
    "\<forall> x. purePotency x \<longrightarrow> \<not> actualOnItsOwn x"
    "purePotency primeMatter"
  shows "\<not> actualOnItsOwn primeMatter \<and> \<not> madeOnItsOwn primeMatter"
  using assms by blast

lemma near_nothing_is_a_created_capacity_to_receive_form_rather_than_the_absence_of_anything_formable:
  fixes heaven matter :: "'kind"
    and created nearGod nearNothing formable absent :: "'kind \<Rightarrow> bool"
  assumes "created heaven \<and> nearGod heaven"
    "created matter \<and> nearNothing matter \<and> formable matter"
    "\<forall> x. formable x \<longrightarrow> \<not> absent x"
  shows "(created heaven \<and> created matter \<and> \<not> absent matter) \<and> \<not> (\<forall> x. nearNothing x \<longrightarrow> absent x)"
  using assms by blast

lemma explaining_why_one_body_is_dense_and_why_it_has_a_species_leaves_open_why_its_matter_exists:
  fixes density species matter :: "'kind"
    and alteration generation universal :: "'person"
    and explains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains alteration density \<and> \<not> explains alteration species"
    "explains generation species \<and> \<not> explains generation matter"
    "explains universal species \<and> explains universal matter"
  shows "(alteration \<noteq> generation \<and> generation \<noteq> universal) \<and> (explains universal matter \<and> \<not> explains generation matter)"
  using assms by metis

lemma a_cycle_accounting_for_recurrent_generation_can_presuppose_the_matter_which_generation_changes:
  fixes circle pattern matter :: "'kind"
    and accountsForChange accountsForForm presupposes explainsRecipientsBeing :: "'kind \<Rightarrow> bool"
  assumes "accountsForChange circle \<and> accountsForForm pattern"
    "presupposes circle \<and> presupposes pattern"
    "\<forall> x. presupposes x \<longrightarrow> \<not> explainsRecipientsBeing x"
    "\<not> accountsForForm matter"
  shows "(accountsForChange circle \<and> \<not> explainsRecipientsBeing circle) \<and> (accountsForForm pattern \<and> \<not> explainsRecipientsBeing pattern) \<and> pattern \<noteq> matter"
  using assms by metis

lemma a_cause_of_the_composite_under_every_aspect_of_its_being_must_reach_the_material_constituent:
  fixes thing :: "'kind"
    and matter :: "'person"
    and constitutes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and contributes fromFirst fromGenerator :: "'person \<Rightarrow> bool"
  assumes "constitutes matter thing"
    "\<forall> f x. constitutes f x \<longrightarrow> contributes f"
    "\<forall> f. contributes f \<longrightarrow> fromFirst f"
    "\<not> fromGenerator matter"
  shows "(fromFirst matter \<and> \<not> fromGenerator matter) \<and> \<not> (\<forall> f. fromFirst f \<longrightarrow> fromGenerator f)"
  using prime_matter_depends_on_the_cause_of_being[where thing=thing and primeMatter=matter and constitutes=constitutes and contributesToBeing=contributes and fromFirstCause=fromFirst, OF assms(1,2,3)] assms(4) by blast

lemma changing_from_form_to_form_presupposes_a_subject_without_making_the_universal_production_of_that_subject_impossible:
  fixes matter :: "'kind"
    and particularChange universallyProduced :: "'kind \<Rightarrow> bool"
    and hasSubject :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. particularChange x \<longrightarrow> hasSubject x"
    "\<not> hasSubject matter \<and> universallyProduced matter"
  shows "(universallyProduced matter \<and> \<not> particularChange matter) \<and> \<not> (\<forall> x. universallyProduced x \<longrightarrow> hasSubject x)"
  using assms by blast

lemma the_explanatory_priority_of_actuality_is_compatible_with_an_opposition_between_action_and_passivity:
  fixes god matter :: "'kind"
    and actualAgent potential :: "'kind \<Rightarrow> bool"
    and causedBy derivesPower :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actualAgent god"
    "potential matter"
    "\<forall> x. potential x \<longrightarrow> (\<exists> a. actualAgent a \<and> causedBy x a)"
    "\<forall> a. actualAgent a \<longrightarrow> a = god \<or> derivesPower a god"
    "\<forall> x a. causedBy x a \<longrightarrow> derivesPower a god \<longrightarrow> causedBy x god"
  shows "causedBy matter god \<and> \<not> (\<forall> x a. potential x \<longrightarrow> actualAgent a \<longrightarrow> \<not> causedBy x a)"
  using assms by metis

lemma created_matter_can_belong_to_an_actual_whole_without_being_actual_apart_from_form:
  fixes body :: "'kind"
    and matter form :: "'person"
    and belongs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and producedWith :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and actualWhole :: "'kind \<Rightarrow> bool"
    and actualApart :: "'person \<Rightarrow> bool"
  assumes "belongs matter body \<and> belongs form body"
    "actualWhole body"
    "\<forall> f. belongs f body \<longrightarrow> producedWith f body"
    "\<not> actualApart matter"
  shows "(actualWhole body \<and> producedWith matter body \<and> producedWith form body) \<and> \<not> (\<forall> f. producedWith f body \<longrightarrow> actualApart f)"
  using assms by blast

lemma formlessness_in_the_sense_of_undifferentiated_arrangement_is_compatible_with_something_actually_formed:
  fixes matter :: "'person"
    and mixture arrangement :: "'kind"
    and hasForm :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasForm matter mixture"
    "\<not> hasForm matter arrangement"
  shows "((\<exists> f. hasForm matter f) \<and> mixture \<noteq> arrangement) \<and> \<not> ((\<not> hasForm matter arrangement) \<longrightarrow> (\<forall> f. \<not> hasForm matter f))"
  using lack_of_a_differentiated_form_need_not_leave_matter_without_any_form[where matter=matter and mixture=mixture and arrangement=arrangement and hasForm=hasForm, OF assms] assms by blast

end
