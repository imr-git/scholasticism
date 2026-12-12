theory Aquinas_ThroughTheSonAndTheOrderOfAction
  imports Aquinas_OriginFromTheFatherAndTheArgumentForTheFilioque
begin

lemma equating_through_with_nonimmediacy_in_every_respect_would_exclude_immediate_origin_from_the_father:
  fixes father :: "'kind"
    and immediate throughAnother :: "'kind \<Rightarrow> bool"
  assumes "immediate father"
    "\<forall> x. throughAnother x \<longrightarrow> \<not> immediate x"
  shows "\<not> throughAnother father"
  using assms by blast

lemma greater_dependence_on_the_father_follows_from_reception_only_if_every_received_power_is_weaker:
  fixes father son :: "'person"
    and receives greater :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "receives son father"
    "\<not> greater father son"
  shows "\<not> (\<forall> a b. receives b a \<longrightarrow> greater a b)"
  using assms by blast

lemma requiring_a_gap_between_generation_and_procession_would_contradict_the_spirits_eternal_procession:
  fixes born proceeds :: "'kind \<Rightarrow> bool"
    and temporalOrder :: "bool"
  assumes "temporalOrder \<longrightarrow> (\<exists> t. born t \<and> \<not> proceeds t)"
    "\<forall> t. proceeds t"
  shows "\<not> temporalOrder"
  using assms by blast

lemma an_unrestricted_converse_for_acts_through_would_force_the_unaccepted_reverse_formula:
  fixes father son :: "'person"
    and through :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. through x y \<longrightarrow> through y x"
    "\<not> through son father"
  shows "\<not> through father son"
  using assms by blast

lemma hilarys_prayer_names_the_father_as_source_and_the_only_begotten_as_the_one_through_whom_the_spirit_is:
  fixes father son spirit :: "'person"
    and fromSource through :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and comprehendsMode :: "'person \<Rightarrow> bool"
  assumes "fromSource spirit father \<and> through spirit son"
    "\<not> comprehendsMode spirit"
  shows "(fromSource spirit father \<and> through spirit son) \<and> \<not> (\<forall> x. through x son \<longrightarrow> comprehendsMode x)"
  using assms by blast

lemma the_end_the_art_and_the_order_of_another_can_explain_an_artisans_action_in_different_respects:
  fixes gain art order :: "'kind"
    and explanatory :: "'kind \<Rightarrow> bool"
    and kindOf :: "'kind \<Rightarrow> 'kind"
  assumes "explanatory gain \<and> explanatory art \<and> explanatory order"
    "kindOf gain \<noteq> kindOf art \<and> kindOf art \<noteq> kindOf order"
  shows "(explanatory gain \<and> explanatory art \<and> explanatory order) \<and> \<not> (\<forall> x y. explanatory x \<longrightarrow> explanatory y \<longrightarrow> kindOf x = kindOf y)"
  using assms by blast

lemma acting_through_a_hammer_makes_the_hammer_a_principle_at_the_effect_without_making_it_the_reason_the_artisan_acts:
  fixes hammer artisan work :: "'kind"
    and helpsProduce directs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and getsPower :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "helpsProduce hammer work \<and> getsPower hammer artisan"
    "\<not> directs hammer artisan"
  shows "(helpsProduce hammer work \<and> getsPower hammer artisan) \<and> \<not> (\<forall> x. helpsProduce x work \<longrightarrow> directs x artisan)"
  using assms by blast

lemma the_father_through_the_son_depends_on_the_order_of_communication_of_the_one_spirative_power:
  fixes father son spirit :: "'person"
    and communicates spirates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and through :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "communicates father son"
    "spirates son spirit"
    "\<forall> a c x. communicates a c \<longrightarrow> spirates c x \<longrightarrow> through a c x"
    "\<not> communicates son father"
    "through son father spirit \<longrightarrow> communicates son father"
  shows "through father son spirit \<and> \<not> through son father spirit"
  using the_father_spirates_through_the_son[where father=father and son=son and spirit=spirit and communicates=communicates and spirates=spirates and actsThrough=through, OF assms(1-3)] assms(4,5) by blast

lemma an_immediate_parent_and_a_two_step_origin_can_both_belong_to_abel_through_different_relations:
  fixes adam eve abel :: "'person"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource abel adam"
    "fromSource abel eve"
    "fromSource eve adam"
  shows "(fromSource abel adam \<and> (\<exists> p. fromSource abel p \<and> fromSource p adam)) \<and> \<not> (\<forall> x y. (\<exists> p. fromSource x p \<and> fromSource p y) \<longrightarrow> \<not> fromSource x y)"
  using assms by blast

lemma the_distinction_of_spirating_persons_does_not_supply_an_intervening_second_power:
  fixes father son :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource son father"
    "power son = power father"
    "son \<noteq> father"
  shows "(fromSource son father \<and> power son = power father) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> power x \<noteq> power y)"
  using assms by blast

lemma identity_of_the_spirative_power_grounds_equal_efficacy_even_though_the_son_receives_it_from_the_father:
  fixes father son :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and efficacy :: "'kind \<Rightarrow> nat"
    and has hasFromFather :: "'kind \<Rightarrow> bool"
    and life :: "'kind"
    and atTime :: "'kind \<Rightarrow> bool"
  assumes "power father = power son"
    "has life"
    "has (power son)"
    "\<forall> x. has x \<longrightarrow> hasFromFather x"
    "\<forall> t. atTime t"
  shows "(efficacy (power father) = efficacy (power son) \<and> hasFromFather (power son)) \<and> \<not> (\<exists> t. \<not> atTime t)"
  using the_sons_possession_of_spirative_power_and_the_source_of_all_he_has_explain_the_fathers_principality[where life=life and spiration="power son" and has=has and fromFather=hasFromFather and hasPowerAt=atTime, OF assms(2-5)] assms(1) by metis

lemma coeternal_generation_and_communicated_spiration_leave_no_stage_of_the_father_spirating_without_the_son:
  fixes born fatherSpirates sonSpirates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. born t"
    "\<forall> t. fatherSpirates t"
    "\<forall> t. born t \<longrightarrow> fatherSpirates t \<longrightarrow> sonSpirates t"
  shows "(\<forall> t. sonSpirates t) \<and> \<not> (\<exists> t. fatherSpirates t \<and> \<not> sonSpirates t)"
  using no_interval_between_spirations[where born=born and fatherSpirates=fatherSpirates and sonSpirates=sonSpirates, OF assms(1,3)] assms by blast

lemma the_bailiff_and_the_hammer_distinguish_personal_agency_from_a_purely_instrumental_role:
  fixes bailiff hammer :: "'kind"
    and ordered selfAgent actsBy :: "'kind \<Rightarrow> bool"
  assumes "ordered bailiff \<and> selfAgent bailiff"
    "ordered hammer \<and> \<not> selfAgent hammer"
    "\<forall> x. actsBy x \<longleftrightarrow> ordered x \<and> selfAgent x"
  shows "(actsBy bailiff \<and> \<not> actsBy hammer) \<and> \<not> (\<forall> x. ordered x \<longrightarrow> actsBy x)"
  using assms by blast

lemma the_order_that_can_be_reversed_between_distinct_powers_cannot_be_transferred_to_a_single_power:
  fixes father son :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and receives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives son father"
    "power father = power son"
    "\<forall> x. \<not> prior x x"
  shows "receives son father \<and> \<not> prior (power son) (power father)"
  using assms by metis

end
