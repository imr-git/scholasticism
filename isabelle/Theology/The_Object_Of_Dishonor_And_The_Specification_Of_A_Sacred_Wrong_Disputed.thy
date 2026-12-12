theory The_Object_Of_Dishonor_And_The_Specification_Of_A_Sacred_Wrong_Disputed
  imports The_Gravity_Of_Perjury_And_Responsibility_For_An_Oath_Disputed Sacred_Things_And_Reverence
begin

lemma the_civil_use_of_the_name_sacrilege_challenges_a_definition_only_if_its_predication_is_literal:
  fixes calledSacrilege againstSacred :: "'a \<Rightarrow> bool"
    and civilCase :: "'a"
  assumes "calledSacrilege civilCase"
    "\<not> againstSacred civilCase"
  shows "\<not> (\<forall> a. calledSacrilege a \<longrightarrow> againstSacred a)"
  using assms by blast

lemma a_public_office_considered_in_itself_need_not_be_consecrated:
  fixes publicOffice consecrated :: "'o \<Rightarrow> bool"
    and appointment :: "'o"
  assumes "publicOffice appointment"
    "\<not> consecrated appointment"
  shows "\<not> (\<forall> officeItem. publicOffice officeItem \<longrightarrow> consecrated officeItem)"
  using assms by blast

lemma the_argument_from_divine_power_assumes_that_to_violate_something_is_to_destroy_its_sanctity:
  fixes removesSanctity violates :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. \<not> removesSanctity a"
    "\<forall> a. violates a \<longrightarrow> removesSanctity a"
  shows "\<forall> a. \<not> violates a"
  using assms by blast

lemma isidores_example_of_stealing_whats_sacred_has_a_specified_object:
  fixes objectTaken :: "'a \<Rightarrow> 'g"
    and theft :: "'a \<Rightarrow> bool"
    and sacred :: "'g \<Rightarrow> bool"
    and exampleAct :: "'a"
  assumes "theft exampleAct"
    "sacred (objectTaken exampleAct)"
  shows "\<exists> a. theft a \<and> sacred (objectTaken a)"
  using assms by blast

lemma a_ruler_referred_to_divine_providence_can_supply_an_analogical_use_of_a_name:
  fixes comparedToDivineService namedByAnalogy strictSacrilege :: "'a \<Rightarrow> bool"
    and civilCase :: "'a"
  assumes "comparedToDivineService civilCase"
    "\<forall> a. comparedToDivineService a \<longrightarrow> namedByAnalogy a"
    "\<not> strictSacrilege civilCase"
  shows "namedByAnalogy civilCase \<and> \<not> strictSacrilege civilCase"
  using assms by blast

lemma the_appeal_to_a_holy_people_shifts_the_alleged_object_of_dishonor_from_the_office_to_the_community:
  fixes injuresCommunity :: "'o \<Rightarrow> 'c \<Rightarrow> bool"
    and holy :: "'c \<Rightarrow> bool"
    and allegedInjuryToSacred :: "'o \<Rightarrow> bool"
    and appointment :: "'o"
    and community :: "'c"
  assumes "holy community"
    "injuresCommunity appointment community"
    "\<forall> officeItem c. holy c \<longrightarrow> injuresCommunity officeItem c \<longrightarrow> allegedInjuryToSacred officeItem"
  shows "allegedInjuryToSacred appointment"
  using assms by blast

lemma dishonor_can_be_in_the_agent_while_the_object_retains_its_consecration:
  fixes target :: "'a \<Rightarrow> 'g"
    and dishonors :: "'a \<Rightarrow> bool"
    and stillSacred :: "'g \<Rightarrow> bool"
    and act :: "'a"
  assumes "dishonors act"
    "stillSacred (target act)"
  shows "\<not> (\<forall> a. dishonors a \<longrightarrow> \<not> stillSacred (target a))"
  using assms by blast

lemma treating_every_transgression_as_an_attack_on_the_sanctity_of_law_makes_sacrilege_universal:
  fixes sin againstLaw attacksSanctity sacrilege :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> againstLaw a"
    "\<forall> a. againstLaw a \<longrightarrow> attacksSanctity a"
    "\<forall> a. attacksSanctity a \<longrightarrow> sacrilege a"
  shows "\<forall> a. sin a \<longrightarrow> sacrilege a"
  using assms by blast

lemma the_objection_from_several_kinds_of_wrong_depends_on_their_being_exclusive_on_all_grounds:
  fixes materialKind :: "'a \<Rightarrow> 'k"
    and religiousDescription :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "materialKind first \<noteq> materialKind second"
    "religiousDescription first \<and> religiousDescription second"
  shows "\<not> (\<forall> a c. religiousDescription a \<longrightarrow> religiousDescription c \<longrightarrow> materialKind a = materialKind c)"
  using assms by blast

lemma the_objection_demands_a_case_of_sacrilege_without_an_additional_kind_of_wrong:
  fixes sacrilege otherFault :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sacrilege a \<longrightarrow> otherFault a"
  shows "\<not> (\<exists> a. sacrilege a \<and> \<not> otherFault a)"
  using assms by blast

lemma the_contrary_classifies_sacrilege_by_its_opposition_to_the_specific_virtue_of_religion:
  fixes specialVirtue :: "'v \<Rightarrow> bool"
    and opposes :: "'f \<Rightarrow> 'v \<Rightarrow> bool"
    and specificFault :: "'f \<Rightarrow> bool"
    and religion :: "'v"
    and sacrilege :: "'f"
  assumes "specialVirtue religion"
    "opposes sacrilege religion"
    "\<forall> f v. opposes f v \<longrightarrow> specialVirtue v \<longrightarrow> specificFault f"
  shows "specificFault sacrilege"
  using assms by blast

lemma opposition_to_the_words_of_divine_law_and_failure_to_believe_can_describe_different_aspects_of_one_act:
  fixes withholdsAssent distortsWords unbelief sacrilege :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "withholdsAssent act"
    "distortsWords act"
    "\<forall> a. withholdsAssent a \<longrightarrow> unbelief a"
    "\<forall> a. distortsWords a \<longrightarrow> sacrilege a"
  shows "unbelief act \<and> sacrilege act"
  using assms by blast

lemma acts_of_different_material_kinds_can_share_a_formal_description_through_the_end_to_which_they_are_ordered:
  fixes hasOtherVirtuousObject referredToGod explicitlyCultic :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "hasOtherVirtuousObject work"
    "referredToGod work"
    "\<not> explicitlyCultic work"
  shows "\<exists> a. hasOtherVirtuousObject a \<and> referredToGod a \<and> \<not> explicitlyCultic a"
  by (rule sanctity_can_refer_works_of_other_virtues_to_divine_service[where work=work]) (use assms in auto)+

lemma an_action_otherwise_permitted_can_acquire_its_fault_solely_from_the_sacred_place:
  fixes againstSacred otherFault :: "'a \<Rightarrow> bool"
    and actInSanctuary :: "'a"
  assumes "againstSacred actInSanctuary"
    "\<not> otherFault actInSanctuary"
  shows "\<exists> a. againstSacred a \<and> \<not> otherFault a"
  using assms by blast

end
