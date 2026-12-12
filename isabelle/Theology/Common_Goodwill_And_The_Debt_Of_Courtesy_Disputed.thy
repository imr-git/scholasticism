theory Common_Goodwill_And_The_Debt_Of_Courtesy_Disputed
  imports Standards_Of_Wisdom_And_Motive_In_Understatement_Disputed Affability_And_Debt
begin

lemma the_friendship_arising_from_virtue_in_aristotle_and_dionysius_is_friendship_under_an_affective_description:
  fixes virtue lovable groundOfAffectiveFriendship :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. virtue v \<longrightarrow> lovable v"
    "\<forall> v. lovable v \<longrightarrow> groundOfAffectiveFriendship v"
  shows "\<forall> v. virtue v \<longrightarrow> groundOfAffectiveFriendship v"
  using assms by blast

lemma the_objection_from_simulation_requires_that_an_ordinary_sign_of_goodwill_claim_intimate_friendship:
  fixes claimsIntimacy enjoysIntimacy misrepresents :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "claimsIntimacy greeting"
    "\<not> enjoysIntimacy greeting"
    "\<forall> a. claimsIntimacy a \<longrightarrow> \<not> enjoysIntimacy a \<longrightarrow> misrepresents a"
  shows "misrepresents greeting"
  using assms by blast

lemma the_objection_from_ecclesiastes_treats_the_sages_caution_about_pleasure_as_a_ban_on_every_kind:
  fixes bringsPleasure virtuous :: "'a \<Rightarrow> bool"
    and kindAct :: "'a"
  assumes "bringsPleasure kindAct"
    "\<forall> a. bringsPleasure a \<longrightarrow> \<not> virtuous a"
  shows "\<not> virtuous kindAct"
  using assms by blast

lemma sirachs_command_to_be_affable_to_the_poor_places_that_conduct_among_acts_of_virtue:
  fixes commanded virtuousAct :: "'a \<Rightarrow> bool"
    and affabilityToPoor :: "'a"
  assumes "commanded affabilityToPoor"
    "\<forall> a. commanded a \<longrightarrow> virtuousAct a"
  shows "virtuousAct affabilityToPoor"
  using assms by blast

lemma one_can_preserve_the_fitting_outward_order_of_a_social_exchange_without_the_affection_of_perfect_friendship:
  fixes fitsCompany ordersCommonLife goodAsInteraction intimate :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "fitsCompany greeting"
    "\<forall> a. fitsCompany a \<longrightarrow> ordersCommonLife a"
    "\<forall> a. ordersCommonLife a \<longrightarrow> goodAsInteraction a"
    "\<not> intimate greeting"
  shows "goodAsInteraction greeting \<and> \<not> intimate greeting"

proof
  show "goodAsInteraction greeting"
    by (rule fitting_speech_and_conduct_supply_a_distinctive_social_good[where fitsCompany=fitsCompany and ordersCommonLife=ordersCommonLife]) (use assms in auto)+
  show "\<not> intimate greeting" using assms by simp
qed

lemma a_greeting_can_truthfully_signify_goodwill_shared_with_a_stranger_without_professing_intimacy:
  fixes signifies possesses :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and greeting :: "'a"
    and general intimate :: "'g"
  assumes "\<forall> g. signifies greeting g \<longrightarrow> g = general"
    "possesses greeting general"
    "\<not> possesses greeting intimate"
  shows "(\<forall> g. signifies greeting g \<longrightarrow> possesses greeting g) \<and> \<not> signifies greeting intimate"
  using assms by metis

lemma a_letter_can_sadden_its_reader_and_be_welcome_for_the_repentance_it_occasions:
  fixes brings :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and rejoicesIn :: "'g \<Rightarrow> bool"
    and letter :: "'a"
    and sorrow repentance :: "'g"
  assumes "brings letter sorrow"
    "brings letter repentance"
    "rejoicesIn repentance"
    "\<not> rejoicesIn sorrow"
  shows "brings letter sorrow \<and> brings letter repentance \<and> repentance \<noteq> sorrow"
  using assms by metis

lemma excluding_every_debt_from_living_pleasantly_with_others_would_exclude_that_act_from_virtues_attached_to_justice:
  fixes attached owesSomeDebt :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. attached a \<longrightarrow> owesSomeDebt a"
    "\<not> owesSomeDebt act"
  shows "\<not> attached act"
  using assms by blast

lemma classifying_every_pleasure_under_temperance_erases_the_distinction_between_sense_and_social_order:
  fixes dealsWithPleasure belongsToTemperance :: "'a \<Rightarrow> bool"
    and courtesy :: "'a"
  assumes "dealsWithPleasure courtesy"
    "\<forall> a. dealsWithPleasure a \<longrightarrow> belongsToTemperance a"
  shows "belongsToTemperance courtesy"
  using assms by blast

lemma the_charge_of_equal_treatment_assumes_the_same_norm_requires_identical_behaviour_toward_everyone:
  fixes respectsNorm :: "'p \<Rightarrow> bool"
    and response :: "'p \<Rightarrow> 'a"
    and familiar stranger :: "'p"
  assumes "respectsNorm familiar \<and> respectsNorm stranger"
    "\<forall> p q. respectsNorm p \<longrightarrow> respectsNorm q \<longrightarrow> response p = response q"
  shows "response familiar = response stranger"
  using assms by blast

lemma the_enumeration_in_macrobius_supplies_the_classification_of_friendliness_as_attached_to_justice:
  fixes listed alliedToJustice :: "'v \<Rightarrow> bool"
    and friendliness :: "'v"
  assumes "listed friendliness"
    "\<forall> v. listed v \<longrightarrow> alliedToJustice v"
  shows "alliedToJustice friendliness"
  using assms by blast

lemma the_social_ground_of_a_debt_of_honesty_extends_by_analogy_from_truthful_speech_to_fitting_courtesy:
  fixes sustainsCommonLife necessaryForSociety morallyDue legallyDue directedToOther :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "sustainsCommonLife greeting"
    "\<forall> a. sustainsCommonLife a \<longrightarrow> necessaryForSociety a"
    "\<forall> a. necessaryForSociety a \<longrightarrow> morallyDue a"
    "directedToOther greeting"
    "\<not> legallyDue greeting"
  shows "\<exists> a. directedToOther a \<and> morallyDue a \<and> \<not> legallyDue a"
  by (rule dependence_of_common_life_on_mutual_trust_gives_an_argument_for_a_debt_of_honesty[where sustainsTrust=sustainsCommonLife and necessaryToCommonLife=necessaryForSociety and speech=greeting]) (use assms in auto)+

lemma pleasure_arising_from_a_reasonable_social_exchange_need_not_call_for_the_restraint_of_harmful_sensory_pleasure:
  fixes sociallyPleasant harmfulExcess restraintDueOnThatGround :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "sociallyPleasant greeting"
    "\<not> harmfulExcess greeting"
    "\<forall> a. restraintDueOnThatGround a \<longrightarrow> harmfulExcess a"
  shows "\<not> (\<forall> a. sociallyPleasant a \<longrightarrow> restraintDueOnThatGround a)"
  using assms by blast

lemma one_rule_of_suitability_can_assign_different_conduct_to_familiar_people_and_strangers:
  fixes fitting response :: "'p \<Rightarrow> 'a"
    and familiar stranger :: "'p"
  assumes "\<forall> p. response p = fitting p"
    "fitting familiar \<noteq> fitting stranger"
  shows "response familiar \<noteq> response stranger"
  using assms by metis

end
