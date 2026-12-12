theory Charity_And_The_State_Of_Perfection
  imports States_And_Offices
begin

lemma attaining_the_last_end_through_charity_explains_its_place_in_perfection:
  fixes hasCharity unitedToGod attainsEnd :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasCharity person"
    "\<forall> p. hasCharity p \<longrightarrow> unitedToGod p"
    "\<forall> p. unitedToGod p \<longrightarrow> attainsEnd p"
  shows "attainsEnd person"
  using assms by blast

lemma charity_in_a_beginner_does_not_require_removal_of_every_distraction:
  fixes charity opposedToLove distracted :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "charity beginner"
    "distracted beginner"
    "\<forall> p. charity p \<longrightarrow> \<not> opposedToLove p"
  shows "\<exists> p. charity p \<and> \<not> opposedToLove p \<and> distracted p"
  using assms by blast

lemma a_counsel_can_remove_an_obstacle_to_the_fulfillment_of_a_precept:
  fixes removes :: "'c \<Rightarrow> 'o \<Rightarrow> bool"
    and impedesCharity :: "'o \<Rightarrow> bool"
    and assistsLove :: "'c \<Rightarrow> bool"
    and counsel :: "'c"
    and worldlyCare :: "'o"
  assumes "removes counsel worldlyCare"
    "impedesCharity worldlyCare"
    "\<forall> c obstacle. removes c obstacle \<longrightarrow> impedesCharity obstacle \<longrightarrow> assistsLove c"
  shows "assistsLove counsel"
  using assms by blast

lemma exterior_profession_and_interior_fulfillment_are_logically_independent:
  "\<exists>(profession :: bool \<Rightarrow> bool) (fulfillment :: bool \<Rightarrow> bool).
    (\<exists>p. profession p \<and> \<not> fulfillment p) \<and> (\<exists>q. \<not> profession q \<and> fulfillment q)"
  apply (rule exI[where x=id])
  apply (rule exI[where x=Not])
  apply (rule conjI)
   apply (rule exI[where x=True], simp)
  apply (rule exI[where x=False], simp)
  done

lemma religious_profession_and_episcopal_consecration_can_share_a_formal_condition:
  fixes solemn perpetual recognizedState :: "'p \<Rightarrow> bool"
    and religious bishop :: "'p"
  assumes "solemn religious \<and> perpetual religious"
    "solemn bishop \<and> perpetual bishop"
    "\<forall> p. solemn p \<longrightarrow> perpetual p \<longrightarrow> recognizedState p"
  shows "recognizedState religious \<and> recognizedState bishop"
  using assms by blast

lemma sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office:
  fixes sacredOrder holdsCharge permanentlyBound :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "sacredOrder cleric"
    "holdsCharge cleric"
    "\<not> permanentlyBound cleric"
  shows "\<not> (\<forall> p. sacredOrder p \<longrightarrow> holdsCharge p \<longrightarrow> permanentlyBound p)"
  using assms by blast

lemma the_office_of_perfecting_others_has_an_active_role_in_the_order_of_perfection:
  fixes trains rankedAsAgent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and bishop religious :: "'p"
  assumes "trains bishop religious"
    "\<forall> p q. trains p q \<longrightarrow> rankedAsAgent p q"
  shows "\<exists> q. trains bishop q \<and> rankedAsAgent bishop q"
  using assms by blast

lemma shared_order_and_office_leave_state_as_a_separate_dimension_of_comparison:
  fixes orderOf :: "'p \<Rightarrow> 'o"
    and office :: "'p \<Rightarrow> 'j"
    and stateOf :: "'p \<Rightarrow> 's"
    and religious secular :: "'p"
  assumes "orderOf religious = orderOf secular"
    "office religious = office secular"
    "stateOf religious \<noteq> stateOf secular"
  shows "\<not> (\<forall> p q. orderOf p = orderOf q \<longrightarrow> office p = office q \<longrightarrow> stateOf p = stateOf q)"
  using assms by blast

end
