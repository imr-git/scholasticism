theory Aquinas_Names
  imports Aquinas_Vision
begin

lemma a_name_reaches_its_object_through_a_concept:
  fixes god :: "'e"
    and sign :: "'g \<Rightarrow> 'f"
    and refers :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and comprehends :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and ourName :: "'g \<Rightarrow> bool"
  assumes "(\<exists> n. ourName n \<and> refers (sign n) god)"
      "(\<forall> n. ourName n \<longrightarrow> \<not> comprehends (sign n) god)"
  shows "(\<exists> n. ourName n \<and> refers (sign n) god \<and> \<not> comprehends (sign n) god)"
  using assms by blast

lemma absolute_names_reach_the_divine_substance:
  fixes god :: "'e"
    and nameOf :: "'g \<Rightarrow> 'f"
    and pure :: "'f \<Rightarrow> bool"
    and positive :: "'g \<Rightarrow> bool"
    and creatureInstances eminentIn signifiesIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> n. positive n \<longrightarrow> pure (nameOf n))"
      "(\<forall> f. pure f \<longrightarrow> (\<exists> x. creatureInstances f x))"
      "(\<forall> f x. pure f \<longrightarrow> creatureInstances f x \<longrightarrow> eminentIn f god)"
      "(\<forall> f. eminentIn f god \<longrightarrow> signifiesIn f god)"
  shows "(\<forall> n. positive n \<longrightarrow> signifiesIn (nameOf n) god)"
  using assms by blast

lemma perfection_and_mode_of_signifying:
  fixes god :: "'e"
    and simpleName fromCreature :: "'f \<Rightarrow> bool"
    and thingFits modeFits :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> n. simpleName n \<longrightarrow> thingFits n god)"
      "(\<forall> n. simpleName n \<longrightarrow> fromCreature n)"
      "(\<forall> n. fromCreature n \<longrightarrow> \<not> modeFits n god)"
  shows "(\<forall> n. simpleName n \<longrightarrow> thingFits n god \<and> \<not> modeFits n god)"
  using assms by blast

lemma one_referent_diverse_conceptions:
  fixes god :: "'e"
    and a b :: "'g"
    and referent :: "'g \<Rightarrow> 'e"
    and sense :: "'g \<Rightarrow> 'f"
    and synonymous :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "referent a = god"
      "referent b = god"
      "sense a \<noteq> sense b"
      "(\<forall> n m. synonymous n m \<longrightarrow> sense n = sense m)"
  shows "referent a = referent b \<and> \<not> synonymous a b"
  using assms by metis

lemma analogy_has_a_common_ground_and_different_senses:
  fixes creator creature :: "'e"
    and divineSense createdSense :: "'f"
    and effectOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and orderedTo :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and adequate :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "effectOf creature creator"
      "(\<forall> c a. effectOf c a \<longrightarrow> orderedTo createdSense divineSense)"
      "\<not> adequate creature creator"
      "divineSense = createdSense \<longrightarrow> adequate creature creator"
  shows "orderedTo createdSense divineSense \<and> divineSense \<noteq> createdSense"
  using assms by blast

lemma opposed_priorities_of_reality_and_naming:
  fixes god creature :: "'e"
    and properName :: "'f \<Rightarrow> bool"
    and flowsFrom learnedFrom priorInReality priorInNaming :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> n. properName n \<longrightarrow> flowsFrom creature god n)"
      "(\<forall> n. properName n \<longrightarrow> learnedFrom god creature n)"
      "(\<forall> x y n. flowsFrom x y n \<longrightarrow> priorInReality y x n)"
      "(\<forall> x y n. learnedFrom x y n \<longrightarrow> priorInNaming y x n)"
  shows "(\<forall> n. properName n \<longrightarrow> priorInReality god creature n \<and> priorInNaming creature god n)"
  using assms by blast

lemma temporal_predication_from_a_changed_correlative:
  fixes earlier later :: "'t"
    and creatureRelated titleApplies :: "'t \<Rightarrow> bool"
    and divineState :: "'t \<Rightarrow> 't"
  assumes "\<not> creatureRelated earlier"
      "creatureRelated later"
      "(\<forall> t. titleApplies t \<longleftrightarrow> creatureRelated t)"
      "divineState earlier = divineState later"
  shows "\<not> titleApplies earlier \<and> titleApplies later \<and> divineState earlier = divineState later"
  using assms by blast

lemma a_name_from_providence_can_name_the_nature:
  fixes god :: "'e"
    and divineName :: "'g"
    and providence :: "'f"
    and sourceOf :: "'g \<Rightarrow> 'f"
    and bearer :: "'f \<Rightarrow> 'e"
    and intended :: "'g \<Rightarrow> 'e"
  assumes "sourceOf divineName = providence"
      "bearer providence = god"
      "intended divineName = bearer (sourceOf divineName)"
  shows "sourceOf divineName = providence \<and> intended divineName = god"
  using assms by simp

lemma participated_title_without_identity_of_nature:
  fixes god :: "'e"
    and ownsNature sharesLikeness receivesTitle :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. ownsNature x \<longrightarrow> x = god)"
      "(\<forall> x. sharesLikeness x \<longrightarrow> receivesTitle x)"
  shows "(\<forall> x. x \<noteq> god \<longrightarrow> sharesLikeness x \<longrightarrow> receivesTitle x \<and> \<not> ownsNature x)"
  using assms by blast

lemma participation_and_opinion_refer_to_the_primary_sense:
  fixes primary participated supposed :: "'f"
    and containsSense :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and likeness belief :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "likeness participated primary"
      "belief supposed primary"
      "(\<forall> a b. likeness a b \<longrightarrow> containsSense a b)"
      "(\<forall> a b. belief a b \<longrightarrow> containsSense a b)"
      "participated \<noteq> primary"
      "supposed \<noteq> primary"
  shows "(containsSense participated primary \<and> participated \<noteq> primary) \<and> (containsSense supposed primary \<and> supposed \<noteq> primary)"
  using assms by blast

lemma he_who_is_names_essence_under_existence:
  fixes god :: "'e"
    and name :: "'f"
    and signifies :: "'f \<Rightarrow> 'e"
    and essence existence :: "'e \<Rightarrow> 'e"
    and restricts presentTense :: "'f \<Rightarrow> bool"
  assumes "signifies name = existence god"
      "existence god = essence god"
      "\<not> restricts name"
      "presentTense name"
  shows "signifies name = essence god \<and> \<not> restricts name \<and> presentTense name"
  using assms by simp

lemma true_affirmation_of_one_simple_reality:
  fixes god :: "'e"
    and subject predicate :: "'g"
    and reference :: "'g \<Rightarrow> 'e"
    and aspect :: "'g \<Rightarrow> 'f"
    and trueOf :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "reference subject = god"
      "reference predicate = god"
      "aspect subject \<noteq> aspect predicate"
      "(\<forall> s p. reference s = reference p \<longrightarrow> aspect s \<noteq> aspect p \<longrightarrow> trueOf p s)"
  shows "trueOf predicate subject \<and> aspect subject \<noteq> aspect predicate"
  using assms by metis

end
