theory Aquinas_VitalPowers
  imports Aquinas_HumanSoul
begin

lemma a_living_subject_can_lack_a_second_actuality:
  fixes soul sight :: "'e"
    and sleeper :: "'f"
    and presentIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and seeing :: "'f \<Rightarrow> bool"
  assumes "presentIn soul sleeper"
      "\<not> seeing sleeper"
      "soul = sight \<longrightarrow> (\<forall> x. presentIn soul x \<longrightarrow> seeing x)"
  shows "soul \<noteq> sight"
  using assms by blast

lemma diverse_formal_operations_require_more_than_one_power:
  fixes sensitive intellectual :: "'f"
    and formalKind :: "'f \<Rightarrow> 'f"
    and facultyOf :: "'f \<Rightarrow> 'e"
    and determinesKind :: "'e \<Rightarrow> 'f"
  assumes "formalKind sensitive \<noteq> formalKind intellectual"
      "(\<forall> f. formalKind f = determinesKind (facultyOf f))"
  shows "facultyOf sensitive \<noteq> facultyOf intellectual"
  using assms by metis

lemma formal_objects_distinguish_sight_and_hearing:
  fixes sight hearing :: "'e"
    and color sound :: "'f"
    and formalObject :: "'e \<Rightarrow> 'f"
  assumes "formalObject sight = color"
      "formalObject hearing = sound"
      "color \<noteq> sound"
  shows "sight \<noteq> hearing"
  using assms by metis

lemma generation_and_perfection_reverse_the_order_of_faculties:
  fixes intellect sense :: "'e"
    and directs prepares earlierInNature earlierInGeneration :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "directs intellect sense"
      "prepares sense intellect"
      "(\<forall> x y. directs x y \<longrightarrow> earlierInNature x y)"
      "(\<forall> x y. prepares x y \<longrightarrow> earlierInGeneration x y)"
  shows "earlierInNature intellect sense \<and> earlierInGeneration sense intellect"
  using assms by blast

lemma the_subject_of_a_power_follows_the_subject_of_its_operation:
  fixes sight intellect :: "'e"
    and seeing thinking :: "'f"
    and compound soul :: "'g"
    and actOf :: "'e \<Rightarrow> 'f"
    and subjectOfAct :: "'f \<Rightarrow> 'g"
    and subjectOfPower :: "'e \<Rightarrow> 'g"
  assumes "(\<forall> p. subjectOfPower p = subjectOfAct (actOf p))"
      "actOf sight = seeing"
      "actOf intellect = thinking"
      "subjectOfAct seeing = compound"
      "subjectOfAct thinking = soul"
  shows "subjectOfPower sight = compound \<and> subjectOfPower intellect = soul"
  using assms by metis

lemma the_essence_of_the_soul_is_the_root_of_both_kinds_of_power:
  fixes soul bodySoul :: "'e"
    and bearer :: "'f \<Rightarrow> 'e"
    and rootedIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and actualThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> p. bearer p = soul \<or> bearer p = bodySoul)"
      "actualThrough soul soul"
      "actualThrough bodySoul soul"
      "(\<forall> p x. actualThrough (bearer p) x \<longrightarrow> rootedIn p x)"
  shows "(\<forall> p. rootedIn p soul)"
  using assms by metis

lemma a_higher_power_can_be_an_end_and_a_lower_one_a_preparation:
  fixes intellect sense :: "'e"
    and forSakeOf prepares finalPrinciple receptivePrinciple :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "forSakeOf sense intellect"
      "prepares sense intellect"
      "(\<forall> x y. forSakeOf x y \<longrightarrow> finalPrinciple y x)"
      "(\<forall> x y. prepares x y \<longrightarrow> receptivePrinciple x y)"
  shows "finalPrinciple intellect sense \<and> receptivePrinciple sense intellect"
  using assms by blast

lemma a_sensory_power_remains_in_its_root_after_separation:
  fixes vision :: "'e"
    and compound soul :: "'f"
    and subjectOf rootOf :: "'e \<Rightarrow> 'f"
    and survives :: "'f \<Rightarrow> bool"
    and actualPower virtualPower :: "'e \<Rightarrow> bool"
  assumes "subjectOf vision = compound"
      "rootOf vision = soul"
      "\<not> survives compound"
      "survives soul"
      "(\<forall> p. actualPower p \<longrightarrow> survives (subjectOf p))"
      "(\<forall> p. survives (rootOf p) \<longrightarrow> virtualPower p)"
  shows "\<not> actualPower vision \<and> virtualPower vision"
  using assms by metis

lemma appetite_adds_a_faculty_without_an_extra_grade_of_sensitive_life:
  fixes sensitive appetite localMotion :: "'e \<Rightarrow> bool"
    and shellfish :: "'e"
  assumes "sensitive shellfish"
      "(\<forall> x. sensitive x \<longrightarrow> appetite x)"
      "\<not> localMotion shellfish"
  shows "((\<forall> x. sensitive x \<longrightarrow> sensitive x \<and> appetite x)) \<and> ((\<exists> x. sensitive x \<and> \<not> localMotion x))"
  using assms by blast

lemma generation_reaches_another_individual:
  fixes parent offspring :: "'e"
    and generatedBy nourishedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "generatedBy offspring parent"
      "(\<forall> x. \<not> generatedBy x x)"
      "nourishedBy parent parent"
  shows "offspring \<noteq> parent \<and> nourishedBy parent parent"
  using assms by metis

lemma incidental_heating_does_not_amount_to_sensing_heat:
  fixes stone :: "'e"
    and warmed receivesIntentionally sensesHeat :: "'e \<Rightarrow> bool"
  assumes "warmed stone"
      "\<not> receivesIntentionally stone"
      "(\<forall> x. sensesHeat x \<longrightarrow> receivesIntentionally x)"
  shows "warmed stone \<and> \<not> sensesHeat stone"
  using assms by blast

lemma pursuing_an_absent_object_requires_more_than_current_sensation:
  fixes animal :: "'e"
    and food :: "'f"
    and pursues present represented :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and retains :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "pursues animal food"
      "\<not> present animal food"
      "(\<forall> x obj. pursues x obj \<longrightarrow> represented x obj)"
      "(\<forall> x obj. represented x obj \<longrightarrow> \<not> present x obj \<longrightarrow> retains x obj)"
  shows "retains animal food"
  using assms by blast

end
