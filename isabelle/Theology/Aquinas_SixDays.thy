theory Aquinas_SixDays
  imports Aquinas_Genesis
begin

lemma uncovering_dry_land_supplies_the_missing_distinction:
  fixes earth :: "'e"
    and covered exposed visible :: "'e \<Rightarrow> bool"
    and formerly nowCovered :: "'e \<Rightarrow> bool"
  assumes "formerly earth"
      "(\<forall> x. formerly x \<longrightarrow> covered x)"
      "(\<forall> x. formerly x \<longrightarrow> \<not> nowCovered x)"
      "(\<forall> x. covered x \<longrightarrow> \<not> nowCovered x \<longrightarrow> exposed x)"
      "(\<forall> x. exposed x \<longrightarrow> visible x)"
  shows "visible earth"
  using assms by blast

lemma causal_institution_is_distinct_from_actual_germination:
  fixes seedPower plant :: "'e"
    and bestowed onThird germinatesLater :: "'e \<Rightarrow> bool"
    and sourceOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and causallyPresent :: "'e \<Rightarrow> bool"
  assumes "onThird seedPower"
      "(\<forall> x. onThird x \<longrightarrow> bestowed x)"
      "sourceOf seedPower plant"
      "(\<forall> x y. bestowed x \<longrightarrow> sourceOf x y \<longrightarrow> causallyPresent y)"
      "germinatesLater plant"
  shows "causallyPresent plant \<and> germinatesLater plant"
  using assms by blast

lemma the_firmament_cannot_produce_its_luminaries:
  fixes heaven lamp :: "'e"
    and issuedFrom capableOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and initialActual :: "'e \<Rightarrow> bool"
  assumes "initialActual lamp \<or> issuedFrom heaven lamp"
      "(\<forall> x y. issuedFrom x y \<longrightarrow> capableOf x y)"
      "\<not> capableOf heaven lamp"
  shows "initialActual lamp"
  using assms by blast

lemma lights_signify_seasons_and_serve_human_action:
  fixes light :: "'e"
    and season work :: "'f"
    and marks :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and guides :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and serves :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "marks light season"
      "guides season work"
      "(\<forall> x s w. marks x s \<longrightarrow> guides s w \<longrightarrow> serves x w)"
  shows "serves light work"
  using assms by blast

lemma moving_a_luminary_need_not_be_its_substantial_form:
  fixes mover sphere :: "'e"
    and moves informs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and animatedAsAnimal guided :: "'e \<Rightarrow> bool"
  assumes "moves mover sphere"
      "(\<forall> x y. moves x y \<longrightarrow> guided y)"
      "(\<forall> y. animatedAsAnimal y \<longrightarrow> (\<exists> x. informs x y))"
      "(\<forall> x. \<not> informs x sphere)"
  shows "guided sphere \<and> \<not> animatedAsAnimal sphere"
  using assms by blast

lemma swimmers_and_fliers_furnish_the_middle_region:
  fixes bird fish :: "'e"
    and air water middle :: "'f"
    and movesIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and belongsTo :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and adorns :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "movesIn bird air"
      "movesIn fish water"
      "belongsTo air middle"
      "belongsTo water middle"
      "(\<forall> x e r. movesIn x e \<longrightarrow> belongsTo e r \<longrightarrow> adorns x r)"
  shows "adorns bird middle \<and> adorns fish middle"
  using assms by blast

lemma terrestrial_animals_complete_the_corresponding_region:
  fixes beast :: "'e"
    and earth third sixth :: "'f"
    and rangesIn furnishes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and distinguishedOn adornedOn :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and corresponds :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "rangesIn beast earth"
      "(\<forall> x r. rangesIn x r \<longrightarrow> furnishes x r)"
      "distinguishedOn earth third"
      "adornedOn earth sixth"
      "(\<forall> r d e. distinguishedOn r d \<longrightarrow> adornedOn r e \<longrightarrow> corresponds e d)"
  shows "furnishes beast earth \<and> corresponds sixth third"
  using assms by blast

lemma substantial_integrity_precedes_the_final_operation:
  fixes cosmos :: "'e"
    and endOfAge :: "'f"
    and allParts firstPerfection :: "'e \<Rightarrow> bool"
    and finalBeatitude :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and future :: "'f \<Rightarrow> bool"
  assumes "allParts cosmos"
      "(\<forall> x. allParts x \<longrightarrow> firstPerfection x)"
      "finalBeatitude cosmos endOfAge"
      "(\<forall> x t. finalBeatitude x t \<longrightarrow> future t)"
  shows "firstPerfection cosmos \<and> future endOfAge"
  using assms by blast

lemma seventh_day_rest_and_divine_sufficiency:
  fixes subsequent institutedInPrinciple neededForBeatitude :: "'e \<Rightarrow> bool"
    and enjoysSelf :: "bool"
  assumes "(\<forall> x. subsequent x \<longrightarrow> institutedInPrinciple x)"
      "enjoysSelf"
      "enjoysSelf \<longrightarrow> (\<forall> x. \<not> neededForBeatitude x)"
  shows "\<not> ((\<exists> x. subsequent x \<and> \<not> institutedInPrinciple x)) \<and> ((\<forall> x. \<not> neededForBeatitude x))"
  using assms by blast

lemma benediction_and_sanctification_of_the_seventh_day:
  fixes seventh :: "'e"
    and governs multiplies blessed restsInGod holy :: "'e \<Rightarrow> bool"
  assumes "governs seventh"
      "(\<forall> d. governs d \<longrightarrow> multiplies d)"
      "(\<forall> d. multiplies d \<longrightarrow> blessed d)"
      "restsInGod seventh"
      "(\<forall> d. restsInGod d \<longrightarrow> holy d)"
  shows "blessed seventh \<and> holy seventh"
  using assms by blast

lemma three_regions_pair_the_works_of_distinction_and_adornment:
  fixes heavens waters land :: "'e"
    and first second third fourth fifth sixth :: "'f"
    and distinguished furnished :: "'e \<Rightarrow> 'f"
    and matching :: "'f \<Rightarrow> 'f"
  assumes "(\<forall> r. matching (distinguished r) = furnished r)"
      "distinguished heavens = first"
      "distinguished waters = second"
      "distinguished land = third"
      "furnished heavens = fourth"
      "furnished waters = fifth"
      "furnished land = sixth"
  shows "matching first = fourth \<and> matching second = fifth \<and> matching third = sixth"
  using assms by metis

lemma distinct_works_can_be_known_in_one_angelic_day:
  fixes light plants :: "'e"
    and oneDay :: "'f"
    and knownIn :: "'e \<Rightarrow> 'f"
    and placeInOrder :: "'e \<Rightarrow> 'f"
  assumes "knownIn light = oneDay"
      "knownIn plants = oneDay"
      "placeInOrder light \<noteq> placeInOrder plants"
  shows "knownIn light = knownIn plants \<and> light \<noteq> plants"
  using assms by metis

lemma genesis_command_presupposes_a_created_subject:
  fixes command :: "'f"
    and capable :: "'e \<Rightarrow> bool"
    and addressedTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and priorTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> c. addressedTo command c)"
      "(\<forall> c. addressedTo command c \<longrightarrow> capable c)"
      "(\<forall> c. capable c \<longrightarrow> addressedTo command c \<longrightarrow> priorTo c command)"
  shows "(\<exists> c. capable c \<and> priorTo c command)"
  using assms by blast

lemma heaven_and_earth_exhaust_augustines_two_classes:
  fixes spiritual bodily namedHeaven namedEarth :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. spiritual x \<or> bodily x)"
      "(\<forall> x. spiritual x \<longrightarrow> namedHeaven x)"
      "(\<forall> x. bodily x \<longrightarrow> namedEarth x)"
  shows "(\<forall> x. namedHeaven x \<or> namedEarth x)"
  using assms by blast

lemma approval_of_a_completed_work_extends_to_its_beginning:
  fixes second third :: "'e"
    and begunIn completedIn approvedIn :: "'e \<Rightarrow> bool"
    and belongsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and includedInApproval :: "'e \<Rightarrow> bool"
  assumes "begunIn second"
      "completedIn third"
      "belongsTo second third"
      "approvedIn third"
      "(\<forall> x y. begunIn x \<longrightarrow> belongsTo x y \<longrightarrow> completedIn y \<longrightarrow> approvedIn y \<longrightarrow> includedInApproval x)"
  shows "includedInApproval second"
  using assms by blast

lemma the_hovering_spirit_and_the_exclusion_of_need:
  fixes creator creation :: "'e"
    and dominates dependentLove :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dominates creator creation"
      "(\<forall> x y. dependentLove x y \<longrightarrow> dominates y x)"
      "(\<forall> x y. dominates x y \<longrightarrow> \<not> dominates y x)"
  shows "\<not> dependentLove creator creation"
  using assms by blast

lemma the_making_clause_excludes_a_rival_creator:
  fixes god :: "'e"
    and visible :: "'f"
    and created :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and angel :: "'e \<Rightarrow> bool"
  assumes "created god visible"
      "(\<forall> a b x. created a x \<longrightarrow> created b x \<longrightarrow> a = b)"
      "(\<forall> a. angel a \<longrightarrow> a \<noteq> god)"
  shows "(\<forall> a. angel a \<longrightarrow> \<not> created a visible)"
  using assms by blast

lemma evening_precedes_the_following_morning_in_a_cycle:
  fixes firstLight evening morning :: "'e"
    and nextBoundary :: "'e \<Rightarrow> 'e"
    and before :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "nextBoundary firstLight = evening"
      "nextBoundary evening = morning"
      "(\<forall> t. before t (nextBoundary t))"
  shows "before firstLight evening \<and> before evening morning"
  using assms by metis

lemma the_eighth_day_returns_to_the_weekly_beginning:
  fixes first seventh eighth :: "'e"
    and nextDay :: "'e \<Rightarrow> 'e"
    and weeklyName :: "'e \<Rightarrow> 'e"
  assumes "nextDay seventh = eighth"
      "weeklyName (nextDay seventh) = weeklyName first"
  shows "weeklyName eighth = weeklyName first"
  using assms by metis

end
