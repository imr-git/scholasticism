theory Aquinas_AFormWithoutMatterAndTheCauseOfItsBeing
  imports Aquinas_TheUniversalGoodFriendshipAndTheTwoCities
begin

lemma an_omitted_name_excludes_angelic_creation_only_if_the_genesis_account_names_every_creature_expressly:
  fixes angel :: "'kind"
    and made named :: "'kind \<Rightarrow> bool"
  assumes "\<not> named angel"
    "\<forall> k. made k \<longrightarrow> named k"
  shows "\<not> made angel"
  using assms by blast

lemma excluding_a_cause_of_composite_unity_excludes_every_cause_of_angelic_existence_only_if_the_two_classes_of_cause_are_coextensive:
  fixes angel :: "'person"
    and immaterial :: "'person \<Rightarrow> bool"
    and produces unifiesPartsOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "immaterial angel"
    "\<forall> x. immaterial x \<longrightarrow> (\<forall> c. \<not> unifiesPartsOf c x)"
    "\<forall> c x. produces c x \<longrightarrow> unifiesPartsOf c x"
  shows "\<not> (\<exists> c. produces c angel)"
  using assms by blast

lemma the_restriction_of_all_efficient_production_to_giving_form_to_a_recipient_would_exclude_production_of_a_subsistent_form:
  fixes angel :: "'person"
    and produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> f. \<not> receives angel f"
    "\<forall> c x. produces c x \<longrightarrow> (\<exists> f. receives x f)"
  shows "\<not> (\<exists> c. produces c angel)"
  using assms by blast

lemma the_creative_predicate_at_the_close_of_the_psalms_heavenly_list_applies_to_the_angels_already_addressed:
  fixes angel :: "'person"
    and namedInList inPlural made addressed :: "'person \<Rightarrow> bool"
  assumes "namedInList angel"
    "\<forall> x. namedInList x \<longrightarrow> inPlural x"
    "\<forall> x. namedInList x \<longrightarrow> addressed x"
    "\<forall> x. inPlural x \<longrightarrow> made x"
  shows "(addressed angel \<and> made angel) \<and> \<not> (\<forall> x. namedInList x \<longrightarrow> \<not> made x)"
  using assms by blast

lemma subsisting_as_a_form_does_not_make_an_angel_subsistent_existence_itself:
  fixes angel god :: "'person"
    and isAngel beingItself participates subsistingForm :: "'person \<Rightarrow> bool"
    and receivedFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "isAngel angel"
    "subsistingForm angel"
    "\<forall> x. isAngel x \<longrightarrow> x \<noteq> god"
    "\<forall> x. beingItself x \<longrightarrow> x = god"
    "\<forall> x. beingItself x \<or> participates x"
    "\<forall> x. participates x \<longrightarrow> receivedFrom x god"
  shows "(subsistingForm angel \<and> \<not> beingItself angel) \<and> (participates angel \<and> receivedFrom angel god)"
  using angelic_being_is_received_from_god[where god=god and angel=isAngel and subsistent=beingItself and participated=participates and receivedFrom=receivedFrom] assms by blast

lemma the_created_angels_fall_within_the_finished_works_even_if_the_opening_narrative_only_signifies_them_indirectly:
  fixes angel :: "'person"
    and made finished expresslyNamed :: "'person \<Rightarrow> bool"
  assumes "made angel"
    "\<forall> x. made x \<longrightarrow> finished x"
    "\<not> expresslyNamed angel"
  shows "(finished angel \<and> \<not> expresslyNamed angel) \<and> \<not> (\<forall> x. finished x \<longrightarrow> expresslyNamed x)"
  using assms by blast

lemma a_pedagogical_reason_to_withhold_an_explicit_name_can_coexist_with_a_true_indirect_sign_for_its_referent:
  fixes audience :: "'person"
    and angel :: "'kind"
    and leadsToIdolatry withholds signifies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "leadsToIdolatry audience angel"
    "\<forall> a k. leadsToIdolatry a k \<longrightarrow> withholds a k"
    "signifies audience angel"
  shows "(withholds audience angel \<and> signifies audience angel) \<and> \<not> (\<forall> a k. withholds a k \<longrightarrow> \<not> signifies a k)"
  using assms by blast

lemma production_of_an_entire_immaterial_substance_supplies_an_efficient_cause_without_a_cause_that_unites_parts_or_changes_matter:
  fixes angel god :: "'person"
    and made fromMaterial hasUnifyingCause :: "'person \<Rightarrow> bool"
    and priorMaterialFor produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "made angel"
    "produces god angel"
    "\<not> hasUnifyingCause angel"
    "\<forall> x. fromMaterial x \<longrightarrow> (\<exists> m. priorMaterialFor m x)"
    "\<forall> m x. made x \<longrightarrow> \<not> priorMaterialFor m x"
  shows "(produces god angel \<and> \<not> fromMaterial angel \<and> \<not> hasUnifyingCause angel) \<and> \<not> (\<forall> c x. produces c x \<longrightarrow> fromMaterial x \<or> hasUnifyingCause x)"
  using making_from_matter_cannot_exhaust_universal_production[where createdThing=made and fromMaterial=fromMaterial and independentMaterialFor=priorMaterialFor] assms by blast

lemma the_angel_produced_as_a_whole_supplies_a_counterexample_to_every_agents_imparting_a_further_form_to_its_product:
  fixes angel god :: "'person"
    and produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and receivesForm :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "produces god angel"
    "\<forall> f. \<not> receivesForm angel f"
  shows "(\<exists> c. produces c angel) \<and> \<not> (\<forall> c x. produces c x \<longrightarrow> (\<exists> f. receivesForm x f))"
  using assms by blast

end
