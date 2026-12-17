theory The_Form_Of_A_Benefit_And_Four_Ways_Of_Opposing_It
  imports Gratitude_And_Benefit A_Repeated_Fault_And_The_Ground_Of_A_Former_Pardon
begin

lemma a_graver_offense_outside_the_four_named_cases_disproves_their_exhaustion_of_the_gravest_cases:
  fixes listed other :: "'f"
    and inFour :: "'f \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "inFour listed \<and> \<not> inFour other"
    "graver other listed"
  shows "\<not> (\<forall> x y. inFour y \<longrightarrow> graver x y \<longrightarrow> inFour x)"
  using assms by blast

lemma direct_opposition_to_the_form_of_a_pardon_is_a_different_ordering_from_absolute_gravity:
  fixes direct other :: "'f"
    and againstForm :: "'f \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "againstForm direct"
    "\<not> againstForm other"
    "graver other direct"
  shows "(againstForm direct \<and> graver other direct) \<and> \<not> (\<forall> x y. againstForm y \<longrightarrow> graver x y \<longrightarrow> againstForm x)"
  using assms by blast

lemma rabanuss_inclusion_of_a_forgiven_original_debt_prevents_restricting_all_the_debt_in_matthew_to_deeds_after_baptism:
  fixes original subsequent :: "'d"
    and owedOriginally aroseAfterBaptism includedInWhole demanded :: "'d \<Rightarrow> bool"
  assumes "owedOriginally original"
    "\<not> aroseAfterBaptism original"
    "aroseAfterBaptism subsequent"
    "\<forall> d. owedOriginally d \<longrightarrow> includedInWhole d"
    "\<forall> d. aroseAfterBaptism d \<longrightarrow> includedInWhole d"
    "\<forall> d. includedInWhole d \<longrightarrow> demanded d"
  shows "(demanded original \<and> demanded subsequent) \<and> \<not> (\<forall> d. demanded d \<longrightarrow> aroseAfterBaptism d)"
  by (rule rabanuss_reading_of_the_entire_debt_includes_the_original_debt_forgiven_at_baptism[where original=original and subsequent=subsequent and owedOriginally=owedOriginally and aroseAfterBaptism=aroseAfterBaptism and includedInWhole=includedInWhole and demanded=demanded, OF assms(1-6)])

lemma a_past_venial_fault_can_fall_within_the_scope_of_a_benefit_despised_by_a_later_mortal_act_without_a_new_venial_fault_having_that_same_effect:
  fixes oldLight :: "'f"
    and newLight laterGrave :: "'a"
    and pardoned :: "'f \<Rightarrow> bool"
    and despises :: "'a \<Rightarrow> bool"
    and aggravatedBy :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "pardoned oldLight"
    "despises laterGrave \<and> \<not> despises newLight"
    "\<forall> a f. pardoned f \<longrightarrow> (aggravatedBy a f \<longleftrightarrow> despises a)"
  shows "aggravatedBy laterGrave oldLight \<and> \<not> aggravatedBy newLight oldLight"
  using assms by blast

lemma innocence_as_a_greater_absolute_gift_would_entail_greater_ingratitude_only_if_the_recipient_added_no_other_respect_of_comparison:
  fixes innocence pardon :: "'g"
    and greaterGift greaterIngratitude :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "greaterGift innocence pardon"
    "\<forall> a b. greaterGift a b \<longrightarrow> greaterIngratitude a b"
  shows "greaterIngratitude innocence pardon"
  using assms by blast

lemma a_greater_gift_of_preservation_in_itself_can_coexist_with_a_more_gratuitous_pardon_for_an_unworthy_recipient:
  fixes preservation pardon :: "'g"
    and greaterAbsolutely moreGratuitousForRecipient :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "greaterAbsolutely preservation pardon"
    "moreGratuitousForRecipient pardon preservation"
    "\<forall> a c. moreGratuitousForRecipient a c \<longrightarrow> \<not> moreGratuitousForRecipient c a"
  shows "(greaterAbsolutely preservation pardon \<and> moreGratuitousForRecipient pardon preservation) \<and> \<not> (\<forall> a c. greaterAbsolutely a c \<longrightarrow> moreGratuitousForRecipient a c)"
proof -
  have h: "\<not> (\<forall>a c. greaterAbsolutely a c \<longrightarrow> moreGratuitousForRecipient a c)" by (rule magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently[where preservation=preservation and pardon=pardon and greaterAbsolutely=greaterAbsolutely and moreGratuitousForRecipient=moreGratuitousForRecipient, OF assms(1-3)])
  from h assms(1,2) show ?thesis by blast
qed

lemma refusal_to_forgive_a_fellow_servant_can_be_measured_against_the_form_of_the_gift_the_servant_previously_received:
  fixes refusal :: "'a"
    and opposesForm opposesBenefit aggravates :: "'a \<Rightarrow> bool"
  assumes "opposesForm refusal"
    "\<forall> a. opposesForm a \<longrightarrow> opposesBenefit a"
    "\<forall> a. opposesBenefit a \<longrightarrow> aggravates a"
  shows "opposesForm refusal \<and> aggravates refusal"
  by (rule refusal_to_forgive_can_oppose_both_a_benefit_and_the_specific_form_of_that_benefit[where refusal=refusal and opposesForm=opposesForm and opposesBenefit=opposesBenefit and aggravates=aggravates, OF assms(1-3)])

lemma the_four_listed_oppositions_can_be_derived_from_the_givers_remission_and_three_elements_on_the_recipients_side:
  fixes hatred apostasy regret contempt :: "'a"
    and remission faith rejection submission :: "'b"
    and opposes :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and component :: "'b \<Rightarrow> bool"
    and special :: "'a \<Rightarrow> bool"
  assumes "component remission \<and> component faith \<and> component rejection \<and> component submission"
    "opposes hatred remission \<and> opposes apostasy faith \<and> opposes regret rejection \<and> opposes contempt submission"
    "\<forall> a b. opposes a b \<longrightarrow> component b \<longrightarrow> special a"
  shows "special hatred \<and> special apostasy \<and> special regret \<and> special contempt"
  using assms by blast

end
