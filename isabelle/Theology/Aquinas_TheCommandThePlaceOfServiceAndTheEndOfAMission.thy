theory Aquinas_TheCommandThePlaceOfServiceAndTheEndOfAMission
  imports Aquinas_TheSoughtDoorAndTheConditionOfTheOrganOfSense
begin

lemma the_exclusion_of_every_local_mission_requires_all_intellectually_directed_acts_to_be_acts_of_contemplation:
  fixes command :: "'act"
    and site :: "'place"
    and intellectual contemplative :: "'act \<Rightarrow> bool"
    and located :: "'act \<Rightarrow> 'place \<Rightarrow> bool"
  assumes "intellectual command"
    "located command site"
    "\<forall> x p. contemplative x \<longrightarrow> \<not> located x p"
  shows "(intellectual command \<and> \<not> contemplative command) \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> contemplative x)"
  using assms by blast

lemma loss_of_the_empyrean_seat_would_imply_loss_of_dignity_only_if_dignity_required_occupying_it:
  fixes court errand :: "'occasion"
    and seated dignified :: "'occasion \<Rightarrow> bool"
  assumes "seated court \<and> dignified court"
    "\<not> seated errand \<and> dignified errand"
  shows "(dignified court \<and> dignified errand \<and> court \<noteq> errand) \<and> \<not> (\<forall> t. dignified t \<longrightarrow> seated t)"
  using assms by metis

lemma the_scribes_need_for_leisure_cannot_be_inferred_for_every_minister_without_a_common_condition_on_attention:
  fixes artisan minister :: "'worker"
    and occupied senseDiverted hindered :: "'worker \<Rightarrow> bool"
  assumes "occupied artisan \<and> occupied minister"
    "senseDiverted artisan \<and> \<not> senseDiverted minister"
    "\<forall> w. occupied w \<longrightarrow> senseDiverted w \<longrightarrow> hindered w"
    "\<forall> w. occupied w \<longrightarrow> hindered w \<longrightarrow> senseDiverted w"
  shows "(hindered artisan \<and> \<not> hindered minister) \<and> \<not> (\<forall> w. occupied w \<longrightarrow> hindered w)"
  using assms by blast

lemma the_one_who_serves_in_lukes_supper_discourse_supplies_a_test_of_rank_inferred_from_service:
  fixes lord disciple :: "'agent"
    and serves greater :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "serves lord disciple"
    "greater lord disciple"
    "\<forall> x y. greater x y \<longrightarrow> \<not> greater y x"
  shows "(serves lord disciple \<and> \<not> greater disciple lord) \<and> \<not> (\<forall> x y. serves x y \<longrightarrow> greater y x)"
  using assms by blast

lemma the_promised_guide_in_exodus_establishes_a_messenger_while_identifying_a_created_spirit_requires_a_further_reading:
  fixes joshua spirit :: "'agent"
    and sent guides enters :: "'agent \<Rightarrow> bool"
    and angelic :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. guides x \<longrightarrow> enters x"
    "sent spirit \<and> guides spirit \<and> angelic spirit"
    "sent joshua \<and> guides joshua \<and> \<not> angelic joshua"
  shows "(enters spirit \<and> enters joshua \<and> spirit \<noteq> joshua) \<and> (\<exists> x. sent x \<and> angelic x) \<and> \<not> (\<forall> x. sent x \<longrightarrow> guides x \<longrightarrow> angelic x)"
  using assms by metis

lemma an_angel_begins_to_be_present_at_the_body_of_its_new_charge_and_acts_for_the_end_of_the_one_who_sends_it:
  fixes angel god :: "'agent"
    and charge :: "'charge"
    and site :: "'place"
    and authorized ordered :: "'charge \<Rightarrow> 'agent \<Rightarrow> bool"
    and performs :: "'agent \<Rightarrow> 'charge \<Rightarrow> bool"
    and ministry :: "'charge \<Rightarrow> bool"
    and prior now sent :: "'agent \<Rightarrow> 'place \<Rightarrow> bool"
  assumes "performs angel charge"
    "authorized charge god"
    "ordered charge god"
    "\<forall> x c. performs x c \<longrightarrow> authorized c god \<longrightarrow> ordered c god \<longrightarrow> ministry c"
    "\<not> prior angel site \<and> now angel site"
    "\<forall> x p. authorized charge god \<longrightarrow> \<not> prior x p \<longrightarrow> now x p \<longrightarrow> sent x p"
  shows "(sent angel site \<and> \<not> prior angel site \<and> now angel site) \<and> ministry charge"
  using the_minister_acts_under_another_and_for_anothers_end[where angel=angel and god=god and charge=charge and authorizedBy=authorized and orderedTo=ordered and performs=performs and ministry=ministry, OF assms(1-4)] assms(2,5,6) by blast

lemma personal_origin_and_a_new_mode_at_an_occupied_destination_leave_a_divine_mission_distinct_from_a_first_local_presence:
  fixes father son angel :: "'agent"
    and world :: "'place"
    and origin :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and wasThere visibleBefore visibleNow :: "'agent \<Rightarrow> 'place \<Rightarrow> bool"
    and mission :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'place \<Rightarrow> bool"
  assumes "origin son father"
    "wasThere son world"
    "\<not> visibleBefore son world \<and> visibleNow son world"
    "\<forall> p q d. origin p q \<longrightarrow> \<not> visibleBefore p d \<longrightarrow> visibleNow p d \<longrightarrow> mission q p d"
    "mission father angel world"
    "\<not> wasThere angel world"
  shows "(mission father son world \<and> wasThere son world) \<and> (mission father angel world \<and> \<not> wasThere angel world) \<and> son \<noteq> angel"
  using personal_origin_and_new_visibility_are_jointly_sufficient_at_a_destination_already_occupied[where father=father and son=son and world=world and origin=origin and wasThere=wasThere and visibleBefore=visibleBefore and visibleNow=visibleNow and mission=mission, OF assms(1-4)] assms(5,6) by metis

lemma an_embodied_thinker_can_remain_in_the_world_while_grasping_an_eternal_object_and_direct_a_second_act_to_a_place:
  fixes thinker :: "'agent"
    and thought deed :: "'act"
    and site :: "'place"
    and embodied :: "'agent \<Rightarrow> bool"
    and considers directs :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
    and located :: "'act \<Rightarrow> 'place \<Rightarrow> bool"
  assumes "embodied thinker"
    "considers thinker thought \<and> \<not> located thought site"
    "directs thinker deed \<and> located deed site"
  shows "(embodied thinker \<and> considers thinker thought \<and> directs thinker deed) \<and> thought \<noteq> deed \<and> \<not> (\<forall> x. directs thinker x \<longrightarrow> \<not> located x site)"
  using assms by metis

lemma leaving_a_throne_preserves_the_kings_dignity_when_the_office_is_held_while_the_fitting_seat_is_unoccupied:
  fixes seated away :: "'occasion"
    and office throne dignity fitting :: "'occasion \<Rightarrow> bool"
  assumes "office seated \<and> office away"
    "throne seated \<and> \<not> throne away"
    "\<forall> t. office t \<longrightarrow> dignity t"
    "\<forall> t. office t \<longrightarrow> fitting t"
  shows "(dignity seated \<and> dignity away \<and> fitting away) \<and> \<not> (\<forall> t. dignity t \<longrightarrow> throne t) \<and> seated \<noteq> away"
  using assms by metis

lemma the_messenger_who_enlightens_the_ignorant_must_retain_access_to_the_light_on_which_that_service_depends:
  fixes mission :: "'occasion"
    and outward enlightens beholds :: "'occasion \<Rightarrow> bool"
  assumes "outward mission \<and> enlightens mission"
    "\<forall> t. \<not> beholds t \<longrightarrow> \<not> enlightens t"
  shows "(outward mission \<and> beholds mission) \<and> \<not> (\<forall> t. outward t \<longrightarrow> \<not> beholds t)"
  using assms by blast

lemma service_for_a_person_can_be_principally_due_to_god_without_reversing_the_natural_order_of_the_two_creatures:
  fixes god angel human :: "'agent"
    and serves helps higher esteems :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "serves angel god \<and> helps angel human"
    "higher angel human"
    "\<forall> a b. higher a b \<longrightarrow> \<not> higher b a"
    "esteems angel human \<and> esteems human angel"
  shows "(serves angel god \<and> helps angel human \<and> \<not> higher human angel) \<and> \<not> (\<forall> a b. esteems a b \<longrightarrow> higher b a)"
  using assms by blast

end
