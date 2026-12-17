theory Deliberating_About_Delay
  imports Moral_Fear_Objects
begin

lemma the_good_lost_does_not_determine_whether_loss_comes_from_a_natural_cause:
  fixes deprivesLife naturalOrigin evilForNature :: "'e \<Rightarrow> bool"
  assumes "deprivesLife aging \<and> deprivesLife persecution" "naturalOrigin aging \<and> \<not> naturalOrigin persecution"
    "\<forall>e. deprivesLife e \<longrightarrow> evilForNature e"
  shows "(evilForNature aging \<and> naturalOrigin aging) \<and> (evilForNature persecution \<and> \<not> naturalOrigin persecution) \<and> \<not> (\<forall>e. evilForNature e \<longrightarrow> naturalOrigin e)"
  using assms by blast

lemma the_same_knowledge_of_mortality_can_accompany_two_different_responses_to_death:
  fixes knows seesNear hopes fears :: "'p \<Rightarrow> bool"
  assumes known: "knows remote \<and> knows imminent" and far: "\<not> seesNear remote" and nearEnough: "seesNear imminent \<and> hopes imminent"
    and need: "\<forall>x. fears x \<longrightarrow> seesNear x" and response: "\<forall>x. seesNear x \<longrightarrow> hopes x \<longrightarrow> fears x"
  shows "(knows remote \<and> \<not> fears remote) \<and> (knows imminent \<and> fears imminent) \<and> \<not> (\<forall>x. knows x \<longrightarrow> fears x)"
  using natural_death_when_it_seems_remote[where knowsDeath=knows and imaginesNear=seesNear and fearsDeath=fears, OF conjunct1[OF known] far need] known nearEnough response by blast

lemma two_future_near_evils_can_differ_in_whether_escape_still_appears_possible:
  fixes future near seenPresent hope feared :: "'e \<Rightarrow> bool"
  assumes "future openCase \<and> future settled" "near openCase \<and> near settled" "hope openCase" "seenPresent settled"
    "\<forall>e. near e \<longrightarrow> hope e \<longrightarrow> feared e" "\<forall>e. seenPresent e \<longrightarrow> \<not> feared e"
  shows "(future openCase \<and> near openCase \<and> feared openCase) \<and> (future settled \<and> near settled \<and> \<not> feared settled) \<and> \<not> (\<forall>e. future e \<longrightarrow> near e \<longrightarrow> feared e)"
  using assms by blast

lemma a_choice_that_delays_death_can_leave_death_eventual_under_every_available_course:
  fixes arrival :: "'c \<Rightarrow> nat"
  assumes later: "arrival ordinary < arrival remedy"
  shows "(\<forall>course. \<exists>t. arrival course \<le> t) \<and>
    (arrival ordinary \<le> arrival ordinary \<and> \<not> arrival remedy \<le> arrival ordinary) \<and> \<not> (\<exists>course. \<forall>t. \<not> arrival course \<le> t)"
  using later by auto

lemma what_is_produced_in_the_universal_order_can_be_resisted_by_a_particular_living_thing:
  fixes produces resists :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "produces universalOrder death" "resists organism death" "\<forall>x e. resists x e \<longrightarrow> \<not> produces x e"
  shows "universalOrder \<noteq> organism \<and> (produces universalOrder death \<and> resists organism death) \<and> \<not> (\<forall>s e. produces s e \<longrightarrow> (\<forall>t. \<not> resists t e))"
  using assms by blast

lemma remoteness_can_allow_a_lesser_fear_without_entailing_its_absence:
  shows "\<exists>none slight near :: nat. none = 0 \<and> 0 < slight \<and> slight < near \<and> \<not> (\<forall>intensity. intensity < near \<longrightarrow> intensity = none)"
  by (rule exI[of _ 0], rule exI[of _ 1], rule exI[of _ 2], auto; presburger)

lemma an_organisms_resistance_to_one_loss_can_ground_fear_before_its_arrival_and_sorrow_afterward:
  fixes present impending fears grieves :: "'t \<Rightarrow> bool"
  assumes "impending before \<and> \<not> present before" "present afterward" "\<forall>t. impending t \<longrightarrow> fears t" "\<forall>t. present t \<longrightarrow> grieves t"
  shows "(fears before \<and> \<not> present before) \<and> (present afterward \<and> grieves afterward) \<and> before \<noteq> afterward"
  using assms by auto

end
