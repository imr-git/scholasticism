theory Consent_Material_Inequality_And_Culpability_Disputed
  imports Injustice_Its_Matter_And_The_Choice_Of_The_Agent_Disputed Moral_Ignorance
begin

lemma taking_every_self_caused_disadvantage_as_a_wrong_to_oneself_would_permit_a_willing_recipient_under_the_objection:
  fixes agent recipient :: "'a \<Rightarrow> 'p"
    and willing :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "agent deed = recipient deed"
    "willing (agent deed) deed"
  shows "willing (recipient deed) deed"
  using assms by metis

lemma the_historical_civic_penalty_invoked_by_aristotle_at_most_implies_some_wrong_under_the_objectors_principle:
  fixes historicallyPenalized :: "'a \<Rightarrow> bool"
    and wrongs :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and action :: "'a"
  assumes "historicallyPenalized action"
    "\<forall> a. historicallyPenalized a \<longrightarrow> (\<exists> p. wrongs a p)"
  shows "\<exists> p. wrongs action p"
  using assms by blast

lemma the_case_of_a_willing_buyer_challenges_the_claim_that_someone_formally_suffers_wrong_only_if_unwilling:
  fixes intendsUnjustSale buyerConsents buyerSuffersFormally :: "'a \<Rightarrow> bool"
    and sale :: "'a"
  assumes "intendsUnjustSale sale \<and> buyerConsents sale"
    "\<forall> a. intendsUnjustSale a \<longrightarrow> buyerSuffersFormally a"
  shows "buyerConsents sale \<and> buyerSuffersFormally sale"
  using assms by blast

lemma the_opposed_roles_of_doing_and_suffering_injustice_place_opposite_conditions_on_the_relevant_wills_in_the_contrary:
  fixes suffersFormally unwilling consents :: "'a \<Rightarrow> bool"
    and transaction :: "'a"
  assumes "\<forall> a. suffersFormally a \<longrightarrow> unwilling a"
    "\<forall> a. unwilling a \<longrightarrow> \<not> consents a"
    "consents transaction"
  shows "\<not> suffersFormally transaction"
  using assms by blast

lemma a_person_who_voluntarily_gives_more_than_a_debt_does_not_formally_suffer_an_involuntary_loss:
  fixes givesExtra willing formallySuffersWrong :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesExtra gift"
    "willing gift"
    "\<forall> a. formallySuffersWrong a \<longrightarrow> \<not> willing a"
  shows "givesExtra gift \<and> \<not> formallySuffersWrong gift"
  using assms by (rule a_voluntary_gift_beyond_a_debt_is_not_involuntary_loss)

lemma a_wrong_to_the_community_or_to_god_and_a_wrong_to_oneself_have_different_relational_terms:
  fixes strictWrong :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person community :: "'p"
  assumes "\<forall> p q. strictWrong p q \<longrightarrow> p \<noteq> q"
    "strictWrong person community"
  shows "strictWrong person community \<and> \<not> strictWrong person person"
  using assms by blast

record unequal_transaction =
  materially_unequal :: bool
  intended_inequality :: bool
  recipient_consent :: bool

definition formally_does_wrong :: "unequal_transaction \<Rightarrow> bool" where
  "formally_does_wrong t = (materially_unequal t \<and> intended_inequality t)"
definition formally_suffers_wrong :: "unequal_transaction \<Rightarrow> bool" where
  "formally_suffers_wrong t = (materially_unequal t \<and> \<not> recipient_consent t)"

lemma the_wills_of_the_agent_and_recipient_can_diverge_in_both_directions_for_the_same_material_inequality:
  "(\<exists>t. formally_does_wrong t \<and> \<not> formally_suffers_wrong t) \<and>
   (\<exists>t. formally_suffers_wrong t \<and> \<not> formally_does_wrong t)"
proof
  show "\<exists>t. formally_does_wrong t \<and> \<not> formally_suffers_wrong t"
    by (rule exI[where x="\<lparr>materially_unequal = True, intended_inequality = True, recipient_consent = True\<rparr>"])
       (simp add: formally_does_wrong_def formally_suffers_wrong_def)
  show "\<exists>t. formally_suffers_wrong t \<and> \<not> formally_does_wrong t"
    by (rule exI[where x="\<lparr>materially_unequal = True, intended_inequality = False, recipient_consent = False\<rparr>"])
       (simp add: formally_does_wrong_def formally_suffers_wrong_def)
qed

lemma an_ignorant_unequal_act_judged_pardonable_in_aristotles_sense_challenges_an_unqualified_claim_about_mortal_culpability:
  fixes materiallyUnjust pardonable mortal :: "'a \<Rightarrow> bool"
    and ignorantAct :: "'a"
  assumes "materiallyUnjust ignorantAct \<and> pardonable ignorantAct"
    "\<forall> a. pardonable a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. materiallyUnjust a \<longrightarrow> mortal a)"
  using assms by blast

lemma a_small_departure_from_the_mean_would_escape_mortal_gravity_under_the_objectors_tolerability_rule:
  fixes slight tolerable mortal :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "slight deed"
    "\<forall> a. slight a \<longrightarrow> tolerable a"
    "\<forall> a. tolerable a \<longrightarrow> \<not> mortal a"
  shows "\<not> mortal deed"
  using assms by blast

lemma one_venial_offense_against_a_virtue_refutes_an_unrestricted_move_from_opposition_to_virtue_to_mortal_gravity:
  fixes opposesVirtue mortal :: "'a \<Rightarrow> bool"
    and venialAct :: "'a"
  assumes "opposesVirtue venialAct \<and> \<not> mortal venialAct"
  shows "\<not> (\<forall> a. opposesVirtue a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_contrary_reaches_mortal_gravity_through_the_relation_of_injustice_to_a_prohibition_of_divine_law:
  fixes unjust violatesDivinePrecept mortalInKind :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "unjust deed"
    "\<forall> a. unjust a \<longrightarrow> violatesDivinePrecept a"
    "\<forall> a. violatesDivinePrecept a \<longrightarrow> mortalInKind a"
  shows "mortalInKind deed"
  using assms by blast

lemma ignorance_of_a_particular_circumstance_that_wholly_removes_voluntariness_can_exclude_personal_imputation:
  fixes causalInvoluntaryIgnorance whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "causalInvoluntaryIgnorance deed"
    "\<forall> a. causalInvoluntaryIgnorance a \<longrightarrow> whollyInvoluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable deed"
  using assms by (rule involuntary_causal_ignorance_can_excuse_entirely)

lemma small_quantity_by_itself_does_not_show_whether_the_person_would_object_to_losing_the_good:
  fixes amount :: "'c \<Rightarrow> nat"
    and recipientObjects :: "'c \<Rightarrow> bool"
    and accepted disputed :: "'c"
  assumes "amount accepted = amount disputed"
    "\<not> recipientObjects accepted \<and> recipientObjects disputed"
  shows "\<not> (\<forall> x y. amount x = amount y \<longrightarrow> (recipientObjects x \<longleftrightarrow> recipientObjects y))"
  using assms by blast

lemma a_disorder_of_passion_that_does_not_injure_a_neighbor_falls_outside_the_particular_argument_for_injustices_gravity:
  fixes disorderedPassion injuresNeighbor :: "'a \<Rightarrow> bool"
    and caseGiven :: "'a"
  assumes "disorderedPassion caseGiven"
    "\<not> injuresNeighbor caseGiven"
  shows "\<not> (\<forall> a. disorderedPassion a \<longrightarrow> injuresNeighbor a)"
  using assms by blast

end
