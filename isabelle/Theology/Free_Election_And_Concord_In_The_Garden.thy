theory Free_Election_And_Concord_In_The_Garden
  imports Lombard_Two_Wills_And_Merit_Arguments Nature_Person_And_The_Different_Acts_Of_Willing
begin

lemma excluding_choice_in_the_strict_sense_would_exclude_free_choice_if_that_is_its_only_possible_act:
  fixes christ :: "'p"
    and free actsInStrictSense :: "'p \<Rightarrow> bool"
  assumes "\<not> actsInStrictSense christ"
    "\<forall> p. free p \<longrightarrow> actsInStrictSense p"
  shows "\<not> free christ"
  using assms by blast

lemma ephesians_attributes_election_to_god_without_the_doubt_that_attends_choice_in_an_ignorant_nature:
  fixes god :: "'p"
    and chooses doubts lacksKnowledge :: "'p \<Rightarrow> bool"
  assumes "chooses god"
    "\<not> lacksKnowledge god"
    "\<forall> p. doubts p \<longrightarrow> lacksKnowledge p"
  shows "(chooses god \<and> \<not> doubts god) \<and> \<not> (\<forall> p. chooses p \<longrightarrow> doubts p)"
  using assms by blast

lemma certainty_excludes_election_if_deliberative_inquiry_is_necessary_for_every_choice:
  fixes elected inquired certain :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. certain a"
    "\<forall> a. certain a \<longrightarrow> \<not> inquired a"
    "\<forall> a. elected a \<longrightarrow> inquired a"
  shows "\<not> (\<exists> a. elected a)"
  using assms by blast

lemma a_settled_judgment_can_determine_election_without_the_inquiry_needed_to_reach_it_in_ignorance:
  fixes deed :: "'a"
    and judgedToBeDone chosen inquired :: "'a \<Rightarrow> bool"
  assumes "judgedToBeDone deed \<and> \<not> inquired deed"
    "\<forall> a. judgedToBeDone a \<longrightarrow> chosen a"
  shows "(chosen deed \<and> \<not> inquired deed) \<and> \<not> (\<forall> a. chosen a \<longrightarrow> inquired a)"
  using assms by blast

lemma impeccability_would_exclude_freedom_if_freedom_must_be_open_to_an_evil_as_well_as_a_good:
  fixes christ :: "'p"
    and free canSin :: "'p \<Rightarrow> bool"
  assumes "\<not> canSin christ"
    "\<forall> p. free p \<longrightarrow> canSin p"
  shows "\<not> free christ"
  using assms by blast

lemma having_a_choice_between_two_goods_can_leave_every_eligible_object_good:
  fixes one another :: "'a"
    and eligible good :: "'a \<Rightarrow> bool"
  assumes "eligible one \<and> eligible another"
    "one \<noteq> another"
    "\<forall> a. eligible a \<longrightarrow> good a"
  shows "(good one \<and> good another \<and> one \<noteq> another) \<and> \<not> (\<forall> a b. eligible a \<longrightarrow> eligible b \<longrightarrow> a = b)"
  using assms by blast

lemma isaiahs_election_of_the_good_exhibits_the_power_whose_act_election_is:
  fixes child :: "'p"
    and good evil :: "'a"
    and elects rejects :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and free :: "'p \<Rightarrow> bool"
  assumes "elects child good \<and> rejects child evil"
    "\<forall> p a. elects p a \<longrightarrow> free p"
  shows "free child \<and> (\<exists> a. elects child a) \<and> rejects child evil"
  using assms by blast

lemma the_psalms_profession_to_do_the_fathers_will_implies_unqualified_agreement_only_under_an_extension_to_every_desire:
  fixes child father :: "'p"
    and intendsToFulfil :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and wants :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "intendsToFulfil child father"
    "\<forall> p q. intendsToFulfil p q \<longrightarrow> (\<forall> a. wants p a \<longleftrightarrow> wants q a)"
  shows "\<forall> a. wants child a \<longleftrightarrow> wants father a"
  using assms by blast

lemma obedience_to_the_father_is_an_object_of_reason_beyond_both_sensory_appetite_and_absolute_natural_willing:
  fixes sense nature reason :: "'f"
    and relatesToFather intendsObedience :: "'f \<Rightarrow> bool"
  assumes "\<not> relatesToFather sense \<and> \<not> relatesToFather nature"
    "intendsObedience reason"
    "\<forall> f. intendsObedience f \<longrightarrow> relatesToFather f"
  shows "(intendsObedience reason \<and> relatesToFather reason) \<and> \<not> intendsObedience sense \<and> \<not> intendsObedience nature"
  using assms by blast

lemma the_friendship_argument_yields_agreement_on_every_object_if_perfect_charity_extends_the_comparison_that_far:
  fixes child father :: "'p"
    and perfectCharity friendship :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and wants :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "perfectCharity child father"
    "\<forall> p q. perfectCharity p q \<longrightarrow> friendship p q"
    "\<forall> p q. friendship p q \<longrightarrow> (\<forall> a. wants p a \<longleftrightarrow> wants q a)"
  shows "\<forall> a. wants child a \<longleftrightarrow> wants father a"
  using assms by blast

lemma beatitude_precludes_an_ungranted_desire_under_the_objections_reading_of_the_comprehensor:
  fixes christ :: "'p"
    and blessed :: "'p \<Rightarrow> bool"
    and wants has :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and divinelyWilled :: "'a \<Rightarrow> bool"
  assumes "blessed christ"
    "\<forall> p a. blessed p \<longrightarrow> wants p a \<longrightarrow> has p a"
    "\<forall> p a. has p a \<longrightarrow> divinelyWilled a"
  shows "\<forall> a. wants christ a \<longrightarrow> divinelyWilled a"
  using assms by blast

lemma vision_with_a_passible_body_leaves_room_for_an_event_contrary_to_natural_appetite:
  fixes christ :: "'p"
    and injury :: "'e"
    and enjoys passible :: "'p \<Rightarrow> bool"
    and harms contraryToNatural :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "enjoys christ"
    "passible christ"
    "harms injury christ"
    "\<forall> e p. passible p \<longrightarrow> harms e p \<longrightarrow> contraryToNatural e p"
  shows "(enjoys christ \<and> contraryToNatural injury christ) \<and> \<not> (\<forall> p. enjoys p \<longrightarrow> (\<forall> e. \<not> contraryToNatural e p))"
  using assms by blast

lemma augustines_reading_of_the_cup_locates_the_distinct_natural_desire_in_the_human_affect_without_attributing_rebellion:
  fixes passion :: "'e"
    and recoils accepts rebels :: "'e \<Rightarrow> bool"
    and showsHumanAffect :: "'e \<Rightarrow> bool"
  assumes "recoils passion"
    "accepts passion"
    "\<forall> e. rebels e \<longrightarrow> \<not> accepts e"
    "\<forall> e. recoils e \<longrightarrow> showsHumanAffect e"
  shows "(showsHumanAffect passion \<and> \<not> rebels passion) \<and> accepts passion"
proof -
  note prayer = the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=passion and recoils=recoils and accepts=accepts and rebels=rebels, OF assms(1,2,3)]
  from prayer assms(2,4) show ?thesis by blast
qed

lemma opposite_termini_imply_contrary_wills_if_the_motion_analogy_is_extended_without_a_qualification_of_respect:
  fixes human divine :: "'w"
    and passion :: "'e"
    and seeks flees :: "'w \<Rightarrow> 'e \<Rightarrow> bool"
    and contrary :: "'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "flees human passion \<and> seeks divine passion"
    "\<forall> a b e. flees a e \<longrightarrow> seeks b e \<longrightarrow> contrary a b"
  shows "contrary human divine"
  using assms by blast

lemma the_application_of_galatians_depends_on_treating_every_disagreement_of_flesh_and_spirit_as_an_impediment:
  fixes christ :: "'p"
    and passion :: "'e"
    and spirited fleshRecoil :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and opposed :: "'p \<Rightarrow> bool"
  assumes "spirited christ passion"
    "fleshRecoil christ passion"
    "\<forall> p e. spirited p e \<longrightarrow> fleshRecoil p e \<longrightarrow> opposed p"
  shows "opposed christ"
  using assms by blast

lemma lukan_agony_yields_conflict_of_wills_if_the_word_always_signifies_a_struggle_between_rational_judgments:
  fixes christ :: "'p"
    and agony contends contrary :: "'p \<Rightarrow> bool"
  assumes "agony christ"
    "\<forall> p. agony p \<longrightarrow> contends p"
    "\<forall> p. contends p \<longrightarrow> contrary p"
  shows "contrary christ"
  using assms by blast

lemma a_human_inclination_permitted_by_divine_willing_can_differ_in_its_immediate_object_without_resisting_that_permission:
  fixes recoil :: "'m"
    and proper permitted resists :: "'m \<Rightarrow> bool"
  assumes "proper recoil"
    "\<forall> m. proper m \<longrightarrow> permitted m"
    "\<forall> m. permitted m \<longrightarrow> \<not> resists m"
  shows "(proper recoil \<and> permitted recoil \<and> \<not> resists recoil) \<and> \<not> (\<forall> m. proper m \<longrightarrow> resists m)"
  using assms by blast

lemma sensory_distress_can_accompany_a_definite_practical_judgment_about_the_good_of_salvation:
  fixes christ :: "'p"
    and fearsIncoming settledForSalvation indecisive sensoryAgony :: "'p \<Rightarrow> bool"
  assumes "fearsIncoming christ"
    "settledForSalvation christ"
    "\<forall> p. settledForSalvation p \<longrightarrow> \<not> indecisive p"
    "\<forall> p. fearsIncoming p \<longrightarrow> sensoryAgony p"
  shows "(sensoryAgony christ \<and> \<not> indecisive christ) \<and> \<not> (\<forall> p. sensoryAgony p \<longrightarrow> indecisive p)"
  using assms by blast

lemma the_conciliar_distinction_of_the_two_natural_wills_is_compatible_with_the_human_wills_following_the_divine_without_resistance:
  fixes christ :: "'person"
    and divine human :: "'nature"
    and purpose :: "'end"
    and will :: "'nature \<Rightarrow> 'will"
    and operation :: "'nature \<Rightarrow> 'operation"
    and natureOfWill :: "'will \<Rightarrow> 'nature"
    and natureOfOperation :: "'operation \<Rightarrow> 'nature"
    and agent :: "'operation \<Rightarrow> 'person"
    and wills :: "'will \<Rightarrow> 'end \<Rightarrow> bool"
    and follows resists :: "'will \<Rightarrow> 'will \<Rightarrow> bool"
  assumes "human \<noteq> divine"
    "\<forall> n. natureOfWill (will n) = n"
    "\<forall> n. natureOfOperation (operation n) = n"
    "agent (operation human) = christ \<and> agent (operation divine) = christ"
    "wills (will human) purpose \<and> wills (will divine) purpose"
    "follows (will human) (will divine)"
    "\<forall> a b. follows a b \<longrightarrow> \<not> resists a b"
  shows "(will human \<noteq> will divine \<and> agent (operation human) = agent (operation divine)) \<and> (wills (will human) purpose \<and> wills (will divine) purpose) \<and> \<not> resists (will human) (will divine)"
proof -
  note council = the_two_natural_wills_and_operations_confessed_against_macarius_can_belong_to_one_and_the_same_acting_person[where christ=christ and divine=divine and human=human and purpose=purpose and will=will and operation=operation and natureOfWill=natureOfWill and natureOfOperation=natureOfOperation and agent=agent and wills=wills, OF assms(1,2,3,4,5)]
  from council assms(6,7) show ?thesis by blast
qed

end
