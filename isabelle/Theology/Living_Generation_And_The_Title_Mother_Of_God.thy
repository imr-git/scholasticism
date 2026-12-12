theory Living_Generation_And_The_Title_Mother_Of_God
  imports The_Bearer_And_Terminus_Of_Birth_And_Its_Two_Measures
begin

lemma material_origin_alone_would_make_the_material_of_an_artifact_its_mother:
  fixes timber bench :: "'p"
    and madeFrom motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "madeFrom bench timber"
    "\<not> motherOf timber bench"
  shows "\<not> (\<forall> product material. madeFrom product material \<longrightarrow> motherOf material product)"
  using assms by blast

lemma restricting_maternity_to_living_generation_keeps_bodily_maternity_and_the_origin_of_an_artifact_distinct:
  fixes mary child timber bench :: "'p"
    and supplies livingGeneration motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "supplies mary child \<and> livingGeneration mary child"
    "supplies timber bench \<and> \<not> livingGeneration timber bench"
    "\<forall> m c. supplies m c \<longrightarrow> livingGeneration m c \<longrightarrow> motherOf m c"
    "\<forall> m c. motherOf m c \<longrightarrow> livingGeneration m c"
  shows "(motherOf mary child \<and> \<not> motherOf timber bench) \<and> \<not> (\<forall> m c. supplies m c \<longrightarrow> motherOf m c)"
  using assms by blast

lemma the_generation_of_eve_from_adam_shows_an_extraordinary_origin_is_insufficient_alone_to_establish_parental_filiation:
  fixes adam eve :: "'p"
    and extraordinaryFrom childOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "extraordinaryFrom eve adam"
    "\<not> childOf eve adam"
  shows "\<not> (\<forall> child parent. extraordinaryFrom child parent \<longrightarrow> childOf child parent)"
  using assms by blast

lemma a_natural_maternal_contribution_and_an_extraordinary_principal_agent_jointly_account_for_the_mode_of_this_birth:
  fixes birth :: "'e"
    and maternal divine extraordinary realMaternity :: "'e \<Rightarrow> bool"
  assumes "maternal birth"
    "divine birth"
    "\<forall> e. divine e \<longrightarrow> extraordinary e"
    "\<forall> e. maternal e \<longrightarrow> realMaternity e"
  shows "realMaternity birth \<and> extraordinary birth"
proof -
  have both: "maternal birth \<and> extraordinary birth" by (rule a_natural_material_contribution_is_compatible_with_supernatural_principal_agency[where conception=birth and naturalMatter=maternal and supernaturalAgent=divine and miraculousWithoutQualification=extraordinary, OF assms(1-3)])
  from both assms(4) show ?thesis by blast
qed

lemma if_a_particular_mode_of_generation_were_required_for_every_mother_its_absence_would_exclude_mary:
  fixes mary :: "'p"
    and mother providesSeed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. mother p \<longrightarrow> providesSeed p"
    "\<not> providesSeed mary"
  shows "\<not> mother mary"
  using assms by blast

lemma a_maternal_origin_sufficient_in_the_source_account_can_be_realized_without_the_additional_condition_proposed_by_the_objection:
  fixes mary :: "'p"
    and maternalOrigin allegedCondition mother :: "'p \<Rightarrow> bool"
  assumes "maternalOrigin mary"
    "\<forall> p. maternalOrigin p \<longrightarrow> mother p"
    "\<not> allegedCondition mary"
  shows "mother mary \<and> \<not> (\<forall> p. mother p \<longrightarrow> allegedCondition p)"
  using assms by blast

lemma matthews_designation_of_jesuss_mother_identifies_the_mother_with_mary_who_is_betrothed_to_joseph:
  fixes mary jesus joseph namedMother :: "'p"
    and motherOf betrothedTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "motherOf namedMother jesus"
    "namedMother = mary"
    "betrothedTo mary joseph"
  shows "\<exists> p. motherOf p jesus \<and> betrothedTo p joseph"
  using assms by auto

lemma an_exact_wording_test_for_every_valid_title_would_exclude_a_title_not_found_verbatim_in_scripture:
  fixes title :: "'n"
    and expresslyWritten warranted :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. warranted n \<longrightarrow> expresslyWritten n"
    "\<not> expresslyWritten title"
  shows "\<not> warranted title"
  using assms by blast

lemma matthew_on_jesuss_mother_and_john_on_the_true_god_yield_the_title_even_without_the_derived_formula_in_either_premise:
  fixes mary jesus word :: "'p"
    and motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and trulyGod :: "'p \<Rightarrow> bool"
  assumes "motherOf mary jesus"
    "jesus = word"
    "trulyGod word"
  shows "\<exists> p. trulyGod p \<and> motherOf mary p"
proof -
  have maternity: "motherOf mary word" by (rule a_maternal_relation_transfers_across_identity_of_the_person_named[where mary=mary and bornOfMary=jesus and divineWord=word and motherOf=motherOf, OF assms(1,2)])
  from maternity assms(3) show ?thesis by blast
qed

lemma if_maternity_to_a_person_required_giving_origin_to_every_nature_of_that_person_the_ungenerated_divinity_would_exclude_the_title:
  fixes mary son :: "'p"
    and divinity :: "'n"
    and motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hasNature supplies :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "hasNature son divinity"
    "\<not> supplies mary divinity"
    "\<forall> m p n. motherOf m p \<longrightarrow> hasNature p n \<longrightarrow> supplies m n"
  shows "\<not> motherOf mary son"
  using assms by blast

lemma cyrils_body_and_soul_analogy_bears_on_predicating_birth_of_a_person_without_deriving_every_constituent_from_the_mother:
  fixes mary word :: "'p"
    and humanity divinity :: "'n"
    and motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and borneAccordingTo fromMother :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "borneAccordingTo word humanity"
    "\<forall> p. borneAccordingTo p humanity \<longrightarrow> motherOf mary p"
    "\<not> fromMother word divinity"
  shows "(motherOf mary word \<and> \<not> fromMother word divinity) \<and> \<not> (\<forall> p. motherOf mary p \<longrightarrow> fromMother p divinity)"
  using assms by blast

lemma a_common_predicate_does_not_determine_one_referent_if_it_is_distributed_over_every_person_in_the_maternal_proposition:
  fixes mary father :: "'p"
    and divine :: "'p \<Rightarrow> bool"
    and motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "divine father"
    "\<not> motherOf mary father"
  shows "\<not> (\<forall> p. divine p \<longrightarrow> motherOf mary p)"
  using assms by blast

lemma the_name_common_to_three_can_designate_the_son_here_while_the_maternal_predicate_fails_of_the_father:
  fixes mary son father :: "'p"
    and divine :: "'p \<Rightarrow> bool"
    and motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "divine son \<and> motherOf mary son"
    "divine father \<and> \<not> motherOf mary father"
  shows "(\<exists> p. divine p \<and> motherOf mary p) \<and> \<not> (\<forall> p. divine p \<longrightarrow> motherOf mary p)"
  using assms by blast

lemma cyrils_first_anathema_connects_emmanuels_divinity_and_the_virgins_bodily_bearing_of_the_word:
  fixes mary emmanuel :: "'p"
    and trulyGod :: "'p \<Rightarrow> bool"
    and bearsInFlesh motherOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "trulyGod emmanuel"
    "bearsInFlesh mary emmanuel"
    "\<forall> m p. bearsInFlesh m p \<longrightarrow> motherOf m p"
  shows "\<exists> p. trulyGod p \<and> motherOf mary p"
  using assms by blast

end
