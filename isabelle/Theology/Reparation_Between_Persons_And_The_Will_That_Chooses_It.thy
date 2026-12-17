theory Reparation_Between_Persons_And_The_Will_That_Chooses_It
  imports Justice_As_Virtue The_Penitential_Choice_And_The_Special_Object_Of_Amendment
begin

lemma satisfying_god_would_make_penance_a_theological_virtue_if_the_recipient_of_reparation_were_its_formal_object:
  fixes penance :: "'h"
    and towardGod hasGodAsObject theological moralJustice :: "'h \<Rightarrow> bool"
  assumes "towardGod penance"
    "\<forall> h. towardGod h \<longrightarrow> hasGodAsObject h"
    "\<forall> h. hasGodAsObject h \<longrightarrow> theological h"
    "\<forall> h. theological h \<longrightarrow> \<not> moralJustice h"
  shows "\<not> moralJustice penance"
  using assms by blast

lemma the_person_to_whom_reparation_is_due_and_the_acts_offered_as_reparation_occupy_distinct_roles:
  fixes act god :: "'x"
    and matterOfReparation addressedTo :: "'x \<Rightarrow> bool"
  assumes "matterOfReparation act"
    "addressedTo god"
    "\<not> matterOfReparation god"
  shows "(matterOfReparation act \<and> addressedTo god) \<and> act \<noteq> god \<and> \<not> (\<forall> x. addressedTo x \<longrightarrow> matterOfReparation x)"
  using assms by metis

lemma bitter_mourning_would_be_incompatible_with_justice_if_the_depth_of_penitential_sorrow_were_itself_an_excess_over_the_mean:
  fixes lament :: "'a"
    and bitter exceedsMean just :: "'a \<Rightarrow> bool"
  assumes "bitter lament"
    "\<forall> a. bitter a \<longrightarrow> exceedsMean a"
    "\<forall> a. just a \<longrightarrow> \<not> exceedsMean a"
  shows "\<not> just lament"
  using assms by blast

lemma a_person_can_offer_all_within_their_power_and_still_owe_more_than_they_can_equally_repay:
  fixes offering :: "'o"
    and allOneCan strictlyEqual accepted countsAsSatisfaction :: "'o \<Rightarrow> bool"
  assumes "allOneCan offering"
    "\<not> strictlyEqual offering"
    "accepted offering"
    "\<forall> x. allOneCan x \<longrightarrow> accepted x \<longrightarrow> countsAsSatisfaction x"
  shows "(countsAsSatisfaction offering \<and> \<not> strictlyEqual offering) \<and> \<not> (\<forall> x. countsAsSatisfaction x \<longrightarrow> strictlyEqual x)"
  using assms by blast

lemma an_exhaustive_division_into_distribution_and_exchange_would_exclude_penance_if_neither_kind_applied:
  fixes penance :: "'h"
    and just distributes commutes :: "'h \<Rightarrow> bool"
  assumes "\<forall> h. just h \<longrightarrow> distributes h \<or> commutes h"
    "\<not> distributes penance \<and> \<not> commutes penance"
  shows "\<not> just penance"
  using assms by blast

lemma voluntary_reparation_by_the_offender_and_judicial_requital_can_both_concern_an_exchange_while_their_agents_differ:
  fixes amendment judicialAct :: "'a"
    and penitent judge :: "'p"
    and agent :: "'a \<Rightarrow> 'p"
    and recompenses requites commutative :: "'a \<Rightarrow> bool"
  assumes "agent amendment = penitent \<and> agent judicialAct = judge"
    "penitent \<noteq> judge"
    "recompenses amendment \<and> requites judicialAct"
    "\<forall> a. recompenses a \<or> requites a \<longrightarrow> commutative a"
  shows "(commutative amendment \<and> commutative judicialAct) \<and> amendment \<noteq> judicialAct"
  using assms by metis

lemma associating_tears_with_prudence_would_assign_penance_to_prudence_only_if_the_virtue_directing_an_act_were_its_proper_species:
  fixes tears :: "'a"
    and penitential prudent specificallyPrudence :: "'a \<Rightarrow> bool"
  assumes "penitential tears"
    "prudent tears"
    "\<forall> a. penitential a \<longrightarrow> prudent a \<longrightarrow> specificallyPrudence a"
  shows "specificallyPrudence tears"
  using assms by blast

lemma the_direction_of_prudence_and_support_of_faith_hope_and_love_can_coincide_in_an_act_specified_by_justice:
  fixes amendment :: "'a"
    and just moral prudent faithInPassion hopesPardon rejectsVice :: "'a \<Rightarrow> bool"
  assumes "just amendment"
    "\<forall> a. just a \<longrightarrow> moral a"
    "\<forall> a. moral a \<longrightarrow> prudent a"
    "faithInPassion amendment \<and> hopesPardon amendment \<and> rejectsVice amendment"
  shows "(just amendment \<and> prudent amendment) \<and> (faithInPassion amendment \<and> hopesPardon amendment \<and> rejectsVice amendment)"
  using assms by blast

lemma a_penitents_voluntary_requital_of_the_fault_can_fall_under_the_general_heading_of_justice:
  fixes act :: "'a"
    and redressesOwnFault reckonsInjury justice :: "'a \<Rightarrow> bool"
  assumes "redressesOwnFault act"
    "\<forall> a. redressesOwnFault a \<longrightarrow> reckonsInjury a"
    "\<forall> a. reckonsInjury a \<longrightarrow> justice a"
  shows "justice act"
  using assms by blast

lemma the_requirement_to_make_amends_to_an_offended_other_grounds_justice_even_where_civil_equality_is_absent:
  fixes amendment :: "'a"
    and repairs seeksRecompense justice equalCivilStanding :: "'a \<Rightarrow> bool"
  assumes "repairs amendment"
    "\<forall> a. repairs a \<longrightarrow> seeksRecompense a"
    "\<forall> a. seeksRecompense a \<longrightarrow> justice a"
    "\<not> equalCivilStanding amendment"
  shows "(justice amendment \<and> \<not> equalCivilStanding amendment) \<and> \<not> (\<forall> a. justice a \<longrightarrow> equalCivilStanding a)"
proof -
  have h: "justice amendment" by (rule reparation_to_an_offended_party_places_penance_within_the_domain_of_justice[where actOfPenance=amendment and repairsOffense=repairs and aimsAtRecompense=seeksRecompense and belongsToJustice=justice, OF assms(1-3)])
  from h assms(4) show ?thesis by blast
qed

lemma identifying_every_penitential_operation_with_sensitive_grief_would_assign_it_to_the_concupiscible_power:
  fixes act :: "'a"
    and penitential sensitiveGrief concupiscible :: "'a \<Rightarrow> bool"
  assumes "penitential act"
    "\<forall> a. penitential a \<longrightarrow> sensitiveGrief a"
    "\<forall> a. sensitiveGrief a \<longrightarrow> concupiscible a"
  shows "concupiscible act"
  using assms by blast

lemma the_passion_of_penitential_sorrow_and_the_choice_to_amend_can_have_different_immediate_subjects:
  fixes feeling choice :: "'a"
    and penitential passion concupiscible :: "'a \<Rightarrow> bool"
  assumes "penitential feeling \<and> passion feeling"
    "\<forall> a. passion a \<longrightarrow> concupiscible a"
    "penitential choice \<and> \<not> concupiscible choice"
  shows "concupiscible feeling \<and> \<not> (\<forall> a. penitential a \<longrightarrow> concupiscible a)"
  using assms by blast

lemma classing_all_desire_for_requital_as_anger_would_locate_penitential_requital_in_the_irascible_power:
  fixes amendment :: "'a"
    and seeksRequital anger irascible :: "'a \<Rightarrow> bool"
  assumes "seeksRequital amendment"
    "\<forall> a. seeksRequital a \<longrightarrow> anger a"
    "\<forall> a. anger a \<longrightarrow> irascible a"
  shows "irascible amendment"
  using assms by blast

lemma one_can_choose_requital_on_rational_grounds_without_experiencing_the_passion_of_anger_at_another:
  fixes amendment angryReaction :: "'a"
    and reasons feelsAnger will irascible :: "'a \<Rightarrow> bool"
  assumes "reasons amendment \<and> feelsAnger angryReaction"
    "\<forall> a. reasons a \<longrightarrow> will a"
    "\<forall> a. feelsAnger a \<longrightarrow> irascible a"
    "\<not> feelsAnger amendment"
  shows "(will amendment \<and> irascible angryReaction) \<and> \<not> (\<forall> a. will a \<longrightarrow> feelsAnger a)"
  using assms by blast

lemma the_past_object_would_locate_repentance_in_memory_if_every_response_to_a_past_event_were_an_act_of_recollection:
  fixes repentance :: "'a"
    and concernsPast recollects locatedInMemory :: "'a \<Rightarrow> bool"
  assumes "concernsPast repentance"
    "\<forall> a. concernsPast a \<longrightarrow> recollects a"
    "\<forall> a. recollects a \<longrightarrow> locatedInMemory a"
  shows "locatedInMemory repentance"
  using assms by blast

lemma presupposing_a_memory_of_the_offense_is_distinct_from_having_memory_as_the_seat_of_the_reparative_choice:
  fixes amendment :: "'a"
    and appetitive presupposesMemory actOfMemory :: "'a \<Rightarrow> bool"
  assumes "appetitive amendment"
    "\<forall> a. appetitive a \<longrightarrow> presupposesMemory a"
    "\<forall> a. appetitive a \<longrightarrow> \<not> actOfMemory a"
  shows "(presupposesMemory amendment \<and> \<not> actOfMemory amendment) \<and> \<not> (\<forall> a. presupposesMemory a \<longrightarrow> actOfMemory a)"
  using assms by blast

lemma requiring_immediate_presence_in_every_power_affected_would_place_penance_in_each_power_it_reforms:
  fixes affects subject :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. affects p"
    "\<forall> p. affects p \<longrightarrow> subject p"
  shows "\<forall> p. subject p"
  using assms by blast

lemma the_will_can_produce_an_effect_in_a_second_power_without_seating_the_same_virtue_immediately_in_that_power:
  fixes will other :: "'p"
    and moves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and immediate receivesEffect :: "'p \<Rightarrow> bool"
  assumes "immediate will"
    "moves will other"
    "\<forall> p q. immediate p \<longrightarrow> moves p q \<longrightarrow> receivesEffect q"
    "\<not> immediate other"
  shows "receivesEffect other \<and> \<not> (\<forall> p. receivesEffect p \<longrightarrow> immediate p)"
  using assms by blast

lemma offering_the_contrite_spirit_as_a_sacrifice_implies_a_voluntary_act_on_the_psalmists_description:
  fixes contrition :: "'a"
    and offersSacrifice voluntary inWill :: "'a \<Rightarrow> bool"
  assumes "offersSacrifice contrition"
    "\<forall> a. offersSacrifice a \<longrightarrow> voluntary a"
    "\<forall> a. voluntary a \<longrightarrow> inWill a"
  shows "inWill contrition"
  using assms by blast

lemma the_relational_object_of_justice_requires_the_rational_appetite_for_the_choice_to_make_amends_to_god:
  fixes will sense :: "'p"
    and due :: "'o"
    and reaches :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and sensible :: "'o \<Rightarrow> bool"
    and seatsVirtue :: "'p \<Rightarrow> bool"
  assumes "\<forall> x. reaches sense x \<longrightarrow> sensible x"
    "\<not> sensible due"
    "reaches will due"
    "\<forall> p. seatsVirtue p \<longleftrightarrow> reaches p due"
  shows "(seatsVirtue will \<and> \<not> seatsVirtue sense) \<and> \<not> reaches sense due"
proof -
  have h: "\<not> reaches sense due" by (rule a_relational_object_requires_the_appetite_informed_by_reason[where reaches=reaches and sensible=sensible and senseAppetite=sense and dueRelation=due, OF assms(1,2)])
  from h assms(3,4) show ?thesis by blast
qed

end
