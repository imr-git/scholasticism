theory Aquinas_TertiaEucharisticParticipation
  imports Aquinas_TertiaEucharisticAccidents
begin

lemma reception_of_the_sign_can_be_distinguished_from_participation_in_its_fruit:
  fixes recipient :: "'e"
    and receivesSign unitedInCharity eatsFruitfully :: "'e \<Rightarrow> bool"
  assumes "receivesSign recipient"
      "\<not> unitedInCharity recipient"
      "(\<forall> x. eatsFruitfully x \<longrightarrow> unitedInCharity x)"
  shows "receivesSign recipient \<and> \<not> eatsFruitfully recipient"
  using assms by blast

lemma angelic_participation_in_christ_does_not_require_belief_under_sensible_signs:
  fixes angel :: "'e"
    and beholdsChrist feedsOnChrist needsSacramentalSigns :: "'e \<Rightarrow> bool"
  assumes "beholdsChrist angel"
      "(\<forall> x. beholdsChrist x \<longrightarrow> feedsOnChrist x)"
      "(\<forall> x. beholdsChrist x \<longrightarrow> \<not> needsSacramentalSigns x)"
  shows "feedsOnChrist angel \<and> \<not> needsSacramentalSigns angel"
  using assms by blast

lemma lack_of_charity_does_not_change_the_object_sacramentally_received:
  fixes sinner :: "'e"
    and sign :: "'f"
    and takesSpecies eatsBody :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and containsBody :: "'f \<Rightarrow> bool"
    and inCharity :: "'e \<Rightarrow> bool"
  assumes "takesSpecies sinner sign"
      "containsBody sign"
      "(\<forall> x y. takesSpecies x y \<longrightarrow> containsBody y \<longrightarrow> eatsBody x y)"
      "\<not> inCharity sinner"
  shows "eatsBody sinner sign \<and> \<not> inCharity sinner"
  using assms by blast

lemma a_profession_of_union_and_the_absence_of_union_make_a_sacramental_sign_false_in_its_use:
  fixes recipient :: "'e"
    and receives professesUnion hasUnion :: "'e \<Rightarrow> bool"
  assumes "receives recipient"
      "(\<forall> x. receives x \<longrightarrow> professesUnion x)"
      "\<not> hasUnion recipient"
  shows "(\<exists> x. professesUnion x \<and> \<not> hasUnion x)"
  using assms by blast

lemma a_worthy_object_of_great_reverence_does_not_make_every_violation_the_greatest_possible:
  fixes thisFault directHatred lesserFault :: "nat"
  assumes "lesserFault < thisFault"
      "thisFault < directHatred"
  shows "lesserFault < thisFault \<and> \<not> ((\<forall> x. x \<le> thisFault))"
  using assms by (metis not_less)

lemma private_knowledge_of_a_fault_can_warrant_admonition_without_warranting_public_refusal:
  fixes caseOfFault :: "'e"
    and knownPrivately publiclyEstablished admonitionPossible publicRefusalWarranted :: "'e \<Rightarrow> bool"
  assumes "knownPrivately caseOfFault"
      "\<not> publiclyEstablished caseOfFault"
      "(\<forall> x. knownPrivately x \<longrightarrow> admonitionPossible x)"
      "(\<forall> x. publicRefusalWarranted x \<longrightarrow> publiclyEstablished x)"
  shows "admonitionPossible caseOfFault \<and> \<not> publicRefusalWarranted caseOfFault"
  using assms by blast

lemma an_involuntary_event_without_a_grave_cause_does_not_establish_a_necessary_obstacle:
  fixes event :: "'e"
    and nocturnalEvent graveFault necessaryObstacle :: "'e \<Rightarrow> bool"
  assumes "nocturnalEvent event"
      "\<not> graveFault event"
      "(\<forall> x. necessaryObstacle x \<longrightarrow> graveFault x)"
  shows "nocturnalEvent event \<and> \<not> necessaryObstacle event"
  using assms by blast

lemma viaticum_supplies_an_exception_to_an_ordinary_fasting_requirement:
  fixes dying :: "'e"
    and alreadyAte needsViaticum canReceive :: "'e \<Rightarrow> bool"
  assumes "alreadyAte dying"
      "needsViaticum dying"
      "(\<forall> x. needsViaticum x \<longrightarrow> canReceive x)"
  shows "\<not> ((\<forall> x. alreadyAte x \<longrightarrow> \<not> canReceive x))"
  using assms by blast

lemma prior_devotion_can_be_evidence_when_a_dying_recipient_cannot_currently_respond:
  fixes person :: "'e"
    and previouslyDevout currentlyResponsive inDangerOfDeath safeReception mayCommunicate :: "'e \<Rightarrow> bool"
  assumes "previouslyDevout person"
      "\<not> currentlyResponsive person"
      "inDangerOfDeath person"
      "safeReception person"
      "(\<forall> x. previouslyDevout x \<longrightarrow> inDangerOfDeath x \<longrightarrow> safeReception x \<longrightarrow> mayCommunicate x)"
  shows "mayCommunicate person \<and> \<not> currentlyResponsive person"
  using assms by blast

lemma the_daily_value_of_the_food_and_the_daily_readiness_of_the_recipient_are_distinct:
  fixes today :: "'e"
    and available remedial wellDisposed shouldReceiveToday :: "'e \<Rightarrow> bool"
  assumes "available today"
      "(\<forall> x. available x \<longrightarrow> remedial x)"
      "\<not> wellDisposed today"
      "(\<forall> x. shouldReceiveToday x \<longrightarrow> wellDisposed x)"
  shows "remedial today \<and> \<not> shouldReceiveToday today"
  using assms by blast

lemma a_liturgical_schedule_determines_occasions_for_fulfilling_a_general_precept:
  fixes appointedDay :: "'e"
    and appointed implementsPrecept :: "'e \<Rightarrow> bool"
  assumes "appointed appointedDay"
      "(\<forall> d. appointed d \<longrightarrow> implementsPrecept d)"
  shows "(\<exists> d. appointed d \<and> implementsPrecept d)"
  using assms by blast

lemma wholeness_under_one_species_and_the_completeness_of_a_celebration_are_different_conditions:
  fixes breadAlone :: "'e"
    and wholeChristReceived bothSpeciesUsed fullRepresentation :: "'e \<Rightarrow> bool"
  assumes "wholeChristReceived breadAlone"
      "\<not> bothSpeciesUsed breadAlone"
      "(\<forall> x. fullRepresentation x \<longrightarrow> bothSpeciesUsed x)"
  shows "wholeChristReceived breadAlone \<and> \<not> fullRepresentation breadAlone"
  using assms by blast

lemma christs_prior_example_extends_the_rule_of_doing_before_teaching_to_his_own_reception:
  fixes christ :: "'e"
    and communion :: "'f"
    and enjoins givesExample practices :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "enjoins christ communion"
      "(\<forall> x. enjoins christ x \<longrightarrow> givesExample christ x)"
      "(\<forall> x y. givesExample x y \<longrightarrow> practices x y)"
  shows "practices christ communion"
  using assms by blast

lemma concealed_treachery_does_not_supply_the_public_ground_for_excluding_judas:
  fixes judas :: "'e"
    and treachery publiclyKnown excludedForFault :: "'e \<Rightarrow> bool"
  assumes "treachery judas"
      "\<not> publiclyKnown judas"
      "(\<forall> x. excludedForFault x \<longrightarrow> publiclyKnown x)"
  shows "treachery judas \<and> \<not> excludedForFault judas"
  using assms by blast

lemma external_contact_with_the_eucharistic_species_does_not_imply_contact_with_christs_own_dimensions:
  fixes contactAtSupper :: "'e"
    and reachesSpecies reachesProperDimensions immediatelyAffectsBody :: "'e \<Rightarrow> bool"
  assumes "reachesSpecies contactAtSupper"
      "\<not> reachesProperDimensions contactAtSupper"
      "(\<forall> x. immediatelyAffectsBody x \<longrightarrow> reachesProperDimensions x)"
  shows "reachesSpecies contactAtSupper \<and> \<not> immediatelyAffectsBody contactAtSupper"
  using assms by blast

lemma a_separated_soul_would_no_longer_be_present_by_concomitance_with_the_body:
  fixes bread :: "'e"
    and body soul :: "'f"
    and direct :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and reallyJoined :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> z. direct bread z \<longrightarrow> z = body)"
      "\<not> reallyJoined body soul"
  shows "\<not> presentByConcomitance direct reallyJoined bread soul"
  using assms unfolding presentByConcomitance_def by auto

end
