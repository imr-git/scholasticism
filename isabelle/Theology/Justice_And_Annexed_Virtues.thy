theory Justice_And_Annexed_Virtues
  imports Justice_In_Act_And_Omission
begin

record relation_of_debt =
  toward_another :: bool
  equivalent_return :: bool
  legally_due :: bool

definition strict_justice :: "relation_of_debt \<Rightarrow> bool" where
  "strict_justice d \<longleftrightarrow> toward_another d \<and> equivalent_return d \<and> legally_due d"

lemma an_obligation_to_another_can_fall_short_of_strict_repayment_in_two_ways:
  assumes "toward_another religion" "\<not> equivalent_return religion"
    "toward_another courtesy" "\<not> legally_due courtesy"
  shows "(toward_another religion \<and> \<not> strict_justice religion) \<and>
    (toward_another courtesy \<and> \<not> strict_justice courtesy)"
  using assms unfolding strict_justice_def by blast

lemma the_first_objection_treats_public_recompense_as_a_species_of_strict_justice:
  fixes isCommutative meetsStrict merelyAnnexed :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "isCommutative act"
    "\<forall> a. isCommutative a \<longrightarrow> meetsStrict a"
    "\<forall> a. merelyAnnexed a \<longrightarrow> \<not> meetsStrict a"
  shows "\<not> merelyAnnexed act"
  using assms by blast

lemma macrobiuss_extra_names_challenge_an_enumeration_by_names:
  fixes macrobius cicero :: "'v \<Rightarrow> bool"
    and innocence :: "'v"
  assumes "macrobius innocence"
    "\<not> cicero innocence"
  shows "\<not> (\<forall> v. macrobius v \<longrightarrow> cicero v)"
  using assms by blast

lemma obligations_toward_superiors_and_inferiors_supply_another_basis_of_enumeration:
  fixes thirdList cicero :: "'v \<Rightarrow> bool"
    and obedience :: "'v"
  assumes "thirdList obedience"
    "\<not> cicero obedience"
  shows "\<exists> v. thirdList v \<and> \<not> cicero v"
  using assms by blast

lemma andronicuss_catalogue_includes_an_entry_for_equitable_exchange:
  fixes andronicus cicero :: "'v \<Rightarrow> bool"
    and exchange :: "'v"
  assumes "andronicus exchange"
    "\<not> cicero exchange"
  shows "\<not> (\<forall> v. andronicus v \<longleftrightarrow> cicero v)"
  using assms by blast

lemma the_equity_objection_turns_on_the_domain_of_the_enumeration:
  fixes equitable listed :: "'v \<Rightarrow> bool"
    and epieikeia :: "'v"
  assumes "equitable epieikeia"
    "\<not> listed epieikeia"
  shows "\<not> (\<forall> v. equitable v \<longrightarrow> listed v)"
  using assms by blast

lemma requesting_a_judgment_and_exercising_the_judges_office_are_distinct:
  fixes seeksFinding exercisesJurisdiction :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "seeksFinding request"
    "\<not> exercisesJurisdiction request"
  shows "\<not> (\<forall> a. seeksFinding a \<longrightarrow> exercisesJurisdiction a)"
  using assms by blast

lemma innocence_can_enter_macrobiuss_list_through_avoidance_of_wrong:
  fixes innocent avoidsWrong preservesEquality :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "innocent act"
    "\<forall> a. innocent a \<longrightarrow> avoidsWrong a"
    "\<forall> a. avoidsWrong a \<longrightarrow> preservesEquality a"
  shows "preservesEquality act"
  using assms by blast

lemma fidelity_in_a_promise_can_be_included_under_truthfulness:
  fixes keepsPromise truthful :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "\<forall> a. keepsPromise a \<longrightarrow> truthful a"
    "truthful utterance"
    "\<not> keepsPromise utterance"
  shows "(\<forall> a. keepsPromise a \<longrightarrow> truthful a) \<and> \<not> (\<forall> a. truthful a \<longrightarrow> keepsPromise a)"
  using assms by blast

lemma andronicuss_good_exchange_belongs_to_particular_justice:
  fixes equitableExchange strict annexedOnly :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "equitableExchange act"
    "\<forall> a. equitableExchange a \<longrightarrow> strict a"
    "\<forall> a. annexedOnly a \<longrightarrow> \<not> strict a"
  shows "\<not> annexedOnly act"
  using assms by blast

lemma equity_is_annexed_to_legal_justice_under_the_relevant_description:
  fixes alliedToLegal alliedToParticular :: "'v \<Rightarrow> bool"
    and equity :: "'v"
  assumes "alliedToLegal equity"
    "\<not> alliedToParticular equity"
  shows "\<not> (\<forall> v. alliedToLegal v \<longrightarrow> alliedToParticular v)"
  using assms by blast

end
