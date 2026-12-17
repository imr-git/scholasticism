theory Aquinas_Truth
  imports Aquinas_Knowledge
begin

lemma an_intentional_work_has_an_exemplar:
  fixes world :: "'e"
    and intentional :: "'e \<Rightarrow> bool"
    and inMind resembles :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "intentional world"
      "(\<forall> x. intentional x \<longrightarrow> (\<exists> f. inMind x f))"
      "(\<forall> x f. intentional x \<longrightarrow> inMind x f \<longrightarrow> resembles x f)"
  shows "(\<exists> f. inMind world f \<and> resembles world f)"
  using assms by blast

lemma plural_exemplars_from_distinct_modes_of_imitation:
  fixes a b :: "'e"
    and mode :: "'e \<Rightarrow> 'f"
    and ideaOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mode a \<noteq> mode b"
      "(\<forall> x. ideaOf (mode x) x)"
  shows "(\<exists> f g. f \<noteq> g \<and> ideaOf f a \<and> ideaOf g b)"
  using assms by blast

lemma cognitive_idea_extends_beyond_production:
  fixes madeAt :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and intelligible hasAccount hasExemplar :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. hasExemplar x \<longrightarrow> (\<exists> t. madeAt x t))"
      "(\<forall> x t. madeAt x t \<longrightarrow> hasExemplar x)"
      "(\<forall> x. intelligible x \<longrightarrow> hasAccount x)"
  shows "((\<forall> x t. madeAt x t \<longrightarrow> hasExemplar x)) \<and> ((\<forall> x. intelligible x \<longrightarrow> ((\<forall> t. \<not> madeAt x t)) \<longrightarrow> hasAccount x \<and> \<not> hasExemplar x))"
  using assms by blast

lemma truth_of_a_work_through_its_principal_intellect:
  fixes work :: "'e"
    and maker spectator :: "'f"
    and originates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and conforms :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and trueRelative :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "originates work maker"
      "(\<forall> x i. originates x i \<longrightarrow> conforms x i \<longrightarrow> trueRelative x i)"
      "conforms work maker"
      "\<not> originates work spectator"
  shows "trueRelative work maker \<and> \<not> originates work spectator"
  using assms by blast

lemma judgment_can_recognize_its_conformity:
  fixes judger sensor :: "'e"
    and composes compares recognizes :: "'e \<Rightarrow> bool"
  assumes "composes judger"
      "(\<forall> x. composes x \<longrightarrow> compares x)"
      "(\<forall> x. recognizes x \<longleftrightarrow> compares x)"
      "\<not> compares sensor"
  shows "recognizes judger \<and> \<not> recognizes sensor"
  using assms by blast

lemma truth_and_being_are_convertible:
  fixes being knowable trueOfThing :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. being x \<longleftrightarrow> knowable x)"
      "(\<forall> x. trueOfThing x \<longleftrightarrow> knowable x)"
  shows "(\<forall> x. being x \<longleftrightarrow> trueOfThing x)"
  using assms by blast

lemma priority_of_truth_relative_to_appetite:
  fixes truth good knowledge appetite :: "'e"
    and correlates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "correlates truth knowledge"
      "correlates good appetite"
      "prior knowledge appetite"
      "(\<forall> a b x y. correlates a x \<longrightarrow> correlates b y \<longrightarrow> prior x y \<longrightarrow> prior a b)"
  shows "prior truth good"
  using assms by blast

lemma the_first_truth_measures_other_being:
  fixes god divineBeing understanding :: "'e"
    and measures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "god = divineBeing"
      "divineBeing = understanding"
      "(\<forall> x. x \<noteq> god \<longrightarrow> measures understanding x)"
  shows "god = understanding \<and> ((\<forall> x. x \<noteq> god \<longrightarrow> measures god x))"
  using assms by metis

lemma many_created_judgments_one_divine_measure:
  fixes model :: "'f"
    and first second :: "'e"
    and judgedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and createdJudgment :: "'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "createdJudgment first \<and> createdJudgment second"
      "(\<forall> x. createdJudgment x \<longrightarrow> judgedBy x model)"
  shows "first \<noteq> second \<and> judgedBy first model \<and> judgedBy second model"
  using assms by blast

lemma eternal_truth_belongs_to_the_eternal_intellect:
  fixes god :: "'e"
    and truthOf :: "'f \<Rightarrow> 'e"
    and eternalTruth :: "'f \<Rightarrow> bool"
    and eternalMind :: "'e \<Rightarrow> bool"
  assumes "(\<forall> f. eternalTruth f \<longrightarrow> eternalMind (truthOf f))"
      "(\<forall> x. eternalMind x \<longrightarrow> x = god)"
  shows "(\<forall> f. eternalTruth f \<longrightarrow> truthOf f = god)"
  using assms by blast

lemma conformity_and_the_two_sources_of_variation:
  fixes earlier later :: "'t"
    and appraisal reality :: "'t \<Rightarrow> 'e"
  assumes "appraisal earlier = reality earlier"
      "appraisal earlier = appraisal later"
      "reality earlier \<noteq> reality later"
  shows "appraisal later \<noteq> reality later"
  using assms by metis

lemma an_object_may_occasion_a_false_judgment:
  fixes object :: "'e"
    and appearance nature :: "'e \<Rightarrow> 'f"
    and observerJudges :: "'e \<Rightarrow> 'f"
    and misleading :: "'e \<Rightarrow> bool"
  assumes "appearance object \<noteq> nature object"
      "observerJudges object = appearance object"
      "(\<forall> x. observerJudges x \<noteq> nature x \<longrightarrow> misleading x)"
  shows "observerJudges object \<noteq> nature object \<and> misleading object"
  using assms by metis

lemma sensory_error_and_the_proper_object:
  fixes proper healthy faithful error :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. proper x \<longrightarrow> healthy x \<longrightarrow> faithful x)"
      "(\<forall> x. error x \<longrightarrow> \<not> faithful x)"
  shows "(\<forall> x. proper x \<longrightarrow> error x \<longrightarrow> \<not> healthy x)"
  using assms by blast

lemma false_composition_can_follow_simple_apprehension:
  fixes thing :: "'e"
    and feature :: "'f"
    and grasped :: "'e \<Rightarrow> bool"
    and attributed holds :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and falseJudgment :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "grasped thing"
      "attributed thing feature"
      "\<not> holds thing feature"
      "(\<forall> x f. attributed x f \<longrightarrow> \<not> holds x f \<longrightarrow> falseJudgment x f)"
  shows "grasped thing \<and> falseJudgment thing feature"
  using assms by blast

lemma falsity_requires_a_positive_apprehension:
  fixes apprehends agrees :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. \<not> apprehends x)"
  shows "((\<forall> x. (apprehends x \<and> \<not> agrees x) \<longrightarrow> \<not> (apprehends x \<and> agrees x))) \<and> ((\<exists> x. \<not> (apprehends x \<and> agrees x) \<and> \<not> (apprehends x \<and> \<not> agrees x)))"
  using assms by blast

end
