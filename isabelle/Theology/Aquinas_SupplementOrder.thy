theory Aquinas_SupplementOrder
  imports Aquinas_SupplementAnointing
begin

lemma receiving_a_good_and_helping_others_receive_it_are_distinct_perfections:
  fixes minister faithful :: "'e"
    and gifted :: "'e \<Rightarrow> bool"
    and mediates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and participatesInGiving :: "'e \<Rightarrow> bool"
  assumes "gifted minister"
      "mediates minister faithful"
      "(\<forall> x y. mediates x y \<longrightarrow> participatesInGiving x)"
  shows "gifted minister \<and> participatesInGiving minister"
  using assms by blast

lemma lombards_definition_combines_an_external_sign_and_an_internal_power:
  fixes order :: "'e"
    and sealMark visibleSign confersPower inwardEffect :: "'e \<Rightarrow> bool"
  assumes "sealMark order"
      "(\<forall> x. sealMark x \<longrightarrow> visibleSign x)"
      "confersPower order"
      "(\<forall> x. confersPower x \<longrightarrow> inwardEffect x)"
  shows "visibleSign order \<and> inwardEffect order"
  using assms by blast

lemma ordination_exemplifies_consecration_through_a_visible_sign:
  fixes ordination :: "'e"
    and visiblySignified consecrates sacrament :: "'e \<Rightarrow> bool"
  assumes "visiblySignified ordination"
      "consecrates ordination"
      "(\<forall> r. visiblySignified r \<longrightarrow> consecrates r \<longrightarrow> sacrament r)"
  shows "sacrament ordination"
  using assms by blast

lemma an_imperative_naming_the_act_can_signify_transmission_of_a_power:
  fixes formula :: "'e"
    and commandsAct namesExercise signifiesTransfer expressesPower :: "'e \<Rightarrow> bool"
  assumes "commandsAct formula"
      "namesExercise formula"
      "(\<forall> f. commandsAct f \<longrightarrow> signifiesTransfer f)"
      "(\<forall> f. namesExercise f \<longrightarrow> signifiesTransfer f \<longrightarrow> expressesPower f)"
  shows "expressesPower formula"
  using assms by blast

lemma the_instrument_suited_to_an_act_can_specify_a_transmitted_office:
  fixes object :: "'e"
    and ministry :: "'f"
    and suitsExercise determinesPower :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and powerFromMinister :: "'f \<Rightarrow> bool"
  assumes "suitsExercise object ministry"
      "(\<forall> x p. suitsExercise x p \<longrightarrow> determinesPower x p)"
      "powerFromMinister ministry"
  shows "determinesPower object ministry \<and> powerFromMinister ministry"
  using assms by blast

lemma a_gift_for_worthy_ministry_calls_for_grace_as_its_condition:
  fixes ordinand :: "'e"
    and appointedForWorthyAction receivesAid receivesGrace :: "'e \<Rightarrow> bool"
  assumes "appointedForWorthyAction ordinand"
      "(\<forall> x. appointedForWorthyAction x \<longrightarrow> receivesAid x)"
      "(\<forall> x. receivesAid x \<longrightarrow> receivesGrace x)"
  shows "receivesGrace ordinand"
  using assms by blast

lemma a_permanent_distinguishing_office_is_marked_by_character:
  fixes lowerOrder :: "'e"
    and setsApart permanent character :: "'e \<Rightarrow> bool"
  assumes "setsApart lowerOrder"
      "permanent lowerOrder"
      "(\<forall> x. setsApart x \<longrightarrow> permanent x \<longrightarrow> character x)"
  shows "character lowerOrder"
  using assms by blast

lemma reception_of_order_presupposes_baptismal_capacity:
  fixes candidate :: "'e"
    and receivesOrder sacramentallyReceptive baptismalCharacter :: "'e \<Rightarrow> bool"
  assumes "receivesOrder candidate"
      "(\<forall> x. receivesOrder x \<longrightarrow> sacramentallyReceptive x)"
      "(\<forall> x. sacramentallyReceptive x \<longrightarrow> baptismalCharacter x)"
  shows "baptismalCharacter candidate"
  using assms by blast

lemma confirmation_may_be_fitting_without_being_necessary_for_validity:
  fixes ordinand :: "'e"
    and baptized confirmed receivesOrder :: "'e \<Rightarrow> bool"
  assumes "receivesOrder ordinand"
      "(\<forall> x. receivesOrder x \<longrightarrow> baptized x)"
      "\<not> confirmed ordinand"
  shows "baptized ordinand \<and> \<not> ((\<forall> x. receivesOrder x \<longrightarrow> confirmed x))"
  using assms by blast

lemma a_higher_order_can_contain_the_power_of_an_omitted_lower_office:
  fixes ordinand :: "'e"
    and receivedHigher formallyReceivedLower holdsLowerPower :: "'e \<Rightarrow> bool"
  assumes "receivedHigher ordinand"
      "\<not> formallyReceivedLower ordinand"
      "(\<forall> x. receivedHigher x \<longrightarrow> holdsLowerPower x)"
  shows "holdsLowerPower ordinand \<and> \<not> formallyReceivedLower ordinand"
  using assms by blast

lemma a_leader_in_divine_matters_cannot_worthily_seek_office_in_known_grave_fault:
  fixes candidate :: "'e"
    and consciousFault fitToGuide seeksWorthily :: "'e \<Rightarrow> bool"
  assumes "consciousFault candidate"
      "(\<forall> x. consciousFault x \<longrightarrow> \<not> fitToGuide x)"
      "(\<forall> x. seeksWorthily x \<longrightarrow> fitToGuide x)"
  shows "\<not> seeksWorthily candidate"
  using assms by blast

lemma the_required_knowledge_tracks_the_scope_of_the_office:
  fixes teacher :: "'e"
    and morals :: "'f"
    and hasCharge :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and prepared :: "'e \<Rightarrow> bool"
    and understands :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "hasCharge teacher morals"
      "prepared teacher"
      "(\<forall> x f. prepared x \<longrightarrow> hasCharge x f \<longrightarrow> understands x f)"
  shows "understands teacher morals"
  using assms by blast

lemma the_ministers_rank_is_not_fixed_by_the_degree_of_personal_grace:
  fixes first second :: "'e"
    and office grace :: "'e \<Rightarrow> 'f"
    and charge :: "'e \<Rightarrow> 'f"
    and fromCharge :: "'f \<Rightarrow> 'f"
  assumes "charge first = charge second"
      "grace first \<noteq> grace second"
      "(\<forall> x. office x = fromCharge (charge x))"
  shows "office first = office second \<and> grace first \<noteq> grace second"
  using assms by metis

lemma a_steward_who_assigns_an_office_beyond_fitness_fails_the_trust:
  fixes steward :: "'e"
    and candidate :: "'f"
    and promotes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and fit :: "'f \<Rightarrow> bool"
    and faithful :: "'e \<Rightarrow> bool"
  assumes "promotes steward candidate"
      "\<not> fit candidate"
      "(\<forall> s c. faithful s \<longrightarrow> promotes s c \<longrightarrow> fit c)"
  shows "\<not> faithful steward"
  using assms by blast

lemma a_good_office_can_be_exercised_unworthily:
  fixes action :: "'e"
    and belongsToOffice gravelyDisordered performedWorthily :: "'e \<Rightarrow> bool"
  assumes "belongsToOffice action"
      "gravelyDisordered action"
      "(\<forall> x. performedWorthily x \<longrightarrow> \<not> gravelyDisordered x)"
  shows "belongsToOffice action \<and> \<not> performedWorthily action"
  using assms by blast

lemma dividing_a_common_task_allows_several_people_to_share_its_service:
  fixes first second :: "'e"
    and aTask bTask :: "'f"
    and serves :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and contributes :: "'e \<Rightarrow> bool"
  assumes "serves first aTask \<and> serves second bTask"
      "(\<forall> x t. serves x t \<longrightarrow> contributes x)"
  shows "contributes first \<and> contributes second"
  using assms by blast

lemma distinct_needs_of_the_people_ground_distinct_preparatory_offices:
  fixes learner obstructed :: "'e"
    and instruction liberation :: "'f"
    and need :: "'e \<Rightarrow> 'f"
    and servesBy :: "'f \<Rightarrow> 'f"
    and reading exorcism :: "'f"
  assumes "need learner = instruction"
      "need obstructed = liberation"
      "servesBy instruction = reading"
      "servesBy liberation = exorcism"
  shows "servesBy (need learner) = reading \<and> servesBy (need obstructed) = exorcism"
  using assms by metis

lemma consecrated_ministry_and_handling_consecrated_things_are_distinct_tests:
  fixes minorOrder :: "'e"
    and holyInItself handlesConsecrated sacredStrictly :: "'e \<Rightarrow> bool"
  assumes "holyInItself minorOrder"
      "\<not> handlesConsecrated minorOrder"
      "(\<forall> x. sacredStrictly x \<longrightarrow> handlesConsecrated x)"
  shows "holyInItself minorOrder \<and> \<not> sacredStrictly minorOrder"
  using assms by blast

lemma orders_can_differ_by_the_proximity_of_their_principal_acts:
  fixes first second :: "'e"
    and chiefAct :: "'e \<Rightarrow> 'f"
    and closer :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "closer (chiefAct first) (chiefAct second)"
      "(\<forall> x y. closer (chiefAct x) (chiefAct y) \<longrightarrow> higher x y)"
  shows "higher first second"
  using assms by blast

lemma the_instrument_of_the_principal_act_identifies_the_conferred_power:
  fixes chalice :: "'e"
    and consecrating :: "'f"
    and suitedTo handedFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and specifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "suitedTo chalice consecrating"
      "handedFor chalice consecrating"
      "(\<forall> x p. suitedTo x p \<longrightarrow> handedFor x p \<longrightarrow> specifies x p)"
  shows "specifies chalice consecrating"
  using assms by blast

lemma a_power_governing_common_ministry_can_distribute_particular_offices:
  fixes bishop :: "'e"
    and charge :: "'f"
    and coordinatesWhole :: "'e \<Rightarrow> bool"
    and partOfCommonWork :: "'f \<Rightarrow> bool"
    and canAppoint :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "coordinatesWhole bishop"
      "partOfCommonWork charge"
      "(\<forall> x f. coordinatesWhole x \<longrightarrow> partOfCommonWork f \<longrightarrow> canAppoint x f)"
  shows "canAppoint bishop charge"
  using assms by blast

lemma valid_reception_and_fruit_can_be_separated_by_an_obstacle:
  fixes caseMatter :: "'e"
    and validSacrament illicitKnowingReception obstacle receivesGrace :: "'e \<Rightarrow> bool"
  assumes "validSacrament caseMatter"
      "illicitKnowingReception caseMatter"
      "(\<forall> x. illicitKnowingReception x \<longrightarrow> obstacle x)"
      "(\<forall> x. receivesGrace x \<longrightarrow> \<not> obstacle x)"
  shows "validSacrament caseMatter \<and> \<not> receivesGrace caseMatter"
  using assms by blast

end
