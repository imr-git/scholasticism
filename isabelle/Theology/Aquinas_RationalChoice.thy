theory Aquinas_RationalChoice
  imports Aquinas_IntellectualFaculty
begin

lemma apprehended_forms_ground_appetite_beyond_natural_inclination:
  fixes animal :: "'e"
    and food :: "'f"
    and cognized naturallyFixed desired :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "cognized animal food"
      "\<not> naturallyFixed animal food"
      "(\<forall> x f. cognized x f \<longrightarrow> desired x f)"
  shows "(\<exists> f. desired animal f \<and> \<not> naturallyFixed animal f)"
  using assms by blast

lemma intellectual_and_sensory_appetite_have_different_movers:
  fixes will senseAppetite :: "'e"
    and universal particular :: "'f"
    and motiveKind :: "'e \<Rightarrow> 'f"
  assumes "motiveKind will = universal"
      "motiveKind senseAppetite = particular"
      "universal \<noteq> particular"
  shows "will \<noteq> senseAppetite"
  using assms by metis

lemma sensuality_is_named_from_inclination_toward_the_sensible_good:
  fixes sensuality :: "'e"
    and sensoryMovement :: "'f"
    and namedFrom :: "'e \<Rightarrow> 'f"
    and kindOf :: "'f \<Rightarrow> 'e"
    and senseAppetite :: "'e"
  assumes "namedFrom sensuality = sensoryMovement"
      "kindOf sensoryMovement = senseAppetite"
      "(\<forall> x. x = kindOf (namedFrom x))"
  shows "sensuality = senseAppetite"
  using assms by metis

lemma removing_an_obstacle_serves_the_concupiscible_end:
  fixes obstacle food :: "'e"
    and irascible concupiscible :: "'f"
    and blocks :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and seeks removes :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and defends :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "blocks obstacle food"
      "seeks concupiscible food"
      "removes irascible obstacle"
      "(\<forall> x y p q. blocks x y \<longrightarrow> seeks p y \<longrightarrow> removes q x \<longrightarrow> defends q p)"
  shows "defends irascible concupiscible"
  using assms by blast

lemma sensitive_urge_alone_does_not_command_human_action:
  fixes urge :: "'e"
    and felt enacted consented :: "'e \<Rightarrow> bool"
  assumes "felt urge"
      "\<not> consented urge"
      "(\<forall> x. enacted x \<longrightarrow> consented x)"
  shows "felt urge \<and> \<not> enacted urge"
  using assms by blast

lemma a_sole_necessary_means_inherits_a_willed_end:
  fixes crossing vessel :: "'e"
    and wills :: "'e \<Rightarrow> bool"
    and availableThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "wills crossing"
      "(\<forall> x. availableThrough crossing x \<longrightarrow> x = vessel)"
      "(\<forall> e. wills e \<longrightarrow> (\<exists> x. availableThrough e x \<and> wills x))"
  shows "wills vessel"
  using assms by metis

lemma an_optional_good_lacks_the_necessity_of_beatitude:
  fixes gift :: "'e"
    and happy :: "'f \<Rightarrow> bool"
    and possesses :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and necessaryForHappiness :: "'e \<Rightarrow> bool"
  assumes "(\<exists> life. happy life \<and> \<not> possesses life gift)"
      "(\<forall> g. necessaryForHappiness g \<longrightarrow> (\<forall> life. happy life \<longrightarrow> possesses life g))"
  shows "\<not> necessaryForHappiness gift"
  using assms by blast

lemma love_and_knowledge_are_ranked_by_their_objects_and_modes:
  fixes god material :: "'e"
    and aboveSoul belowSoul preferLoving preferKnowing :: "'e \<Rightarrow> bool"
  assumes "aboveSoul god"
      "belowSoul material"
      "(\<forall> x. aboveSoul x \<longrightarrow> preferLoving x)"
      "(\<forall> x. belowSoul x \<longrightarrow> preferKnowing x)"
  shows "preferLoving god \<and> preferKnowing material"
  using assms by blast

lemma intellect_and_will_move_each_other_under_different_causes:
  fixes intellect will :: "'e"
    and presentsGood directsExercise finalCause efficientCause :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "presentsGood intellect will"
      "directsExercise will intellect"
      "(\<forall> x y. presentsGood x y \<longrightarrow> finalCause x y)"
      "(\<forall> x y. directsExercise x y \<longrightarrow> efficientCause x y)"
  shows "finalCause intellect will \<and> efficientCause will intellect"
  using assms by blast

lemma distinct_sensory_aspects_share_one_rational_appetite:
  fixes pleasant arduous :: "'e"
    and universalGood :: "'f"
    and intelligibleAspect :: "'e \<Rightarrow> 'f"
    and facultyFor :: "'f \<Rightarrow> 'e"
  assumes "intelligibleAspect pleasant = universalGood"
      "intelligibleAspect arduous = universalGood"
  shows "facultyFor (intelligibleAspect pleasant) = facultyFor (intelligibleAspect arduous)"
  using assms by metis

lemma rational_judgment_admits_opposed_particular_options:
  fixes pursue avoid :: "'e"
    and judgedPossible :: "'e \<Rightarrow> bool"
    and fixedTo :: "'e \<Rightarrow> bool"
  assumes "pursue \<noteq> avoid"
      "judgedPossible pursue \<and> judgedPossible avoid"
      "(\<forall> x. fixedTo x \<longrightarrow> (\<forall> y. judgedPossible y \<longrightarrow> y = x))"
  shows "\<not> ((\<exists> x. fixedTo x))"
  using assms by metis

lemma free_choice_is_a_power_and_can_be_exercised_badly:
  fixes freedom :: "'e"
    and faculty habit fixesQuality openQuality :: "'e \<Rightarrow> bool"
  assumes "faculty freedom \<or> habit freedom"
      "(\<forall> h. habit h \<longrightarrow> fixesQuality h)"
      "openQuality freedom"
      "(\<forall> h. openQuality h \<longrightarrow> \<not> fixesQuality h)"
  shows "faculty freedom"
  using assms by blast

lemma choice_of_a_means_has_an_appetitive_formal_object:
  fixes step :: "'e"
    and means useful soughtAsGood :: "'e \<Rightarrow> bool"
    and appetitiveAct :: "'e \<Rightarrow> bool"
  assumes "means step"
      "(\<forall> x. means x \<longrightarrow> useful x)"
      "(\<forall> x. useful x \<longrightarrow> soughtAsGood x)"
      "(\<forall> x. soughtAsGood x \<longrightarrow> appetitiveAct x)"
  shows "appetitiveAct step"
  using assms by blast

lemma willing_and_choosing_share_the_same_appetitive_power:
  fixes willing choosing :: "'e"
    and simple discursive :: "'f"
    and cognitivePartner :: "'e \<Rightarrow> 'f"
    and cognitivePower :: "'f \<Rightarrow> 'f"
    and appetitivePower :: "'e \<Rightarrow> 'e"
    and proportion :: "'f \<Rightarrow> 'e"
  assumes "cognitivePartner willing = simple"
      "cognitivePartner choosing = discursive"
      "cognitivePower simple = cognitivePower discursive"
      "(\<forall> a. appetitivePower a = proportion (cognitivePower (cognitivePartner a)))"
  shows "appetitivePower willing = appetitivePower choosing"
  using assms by metis

end
