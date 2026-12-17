theory Aquinas_ReflectiveKnowledge
  imports Aquinas_HumanKnowledge
begin

lemma a_mind_perceives_its_existence_through_its_present_operation:
  fixes mind :: "'e"
    and understanding :: "'f"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and awareOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and selfPresent :: "'e \<Rightarrow> bool"
  assumes "performs mind understanding"
      "(\<forall> x f. performs x f \<longrightarrow> awareOf x f)"
      "(\<forall> x f. performs x f \<longrightarrow> awareOf x f \<longrightarrow> selfPresent x)"
  shows "selfPresent mind"
  using assms by blast

lemma a_habit_is_detected_through_its_characteristic_act:
  fixes habit :: "'e"
    and act :: "'f"
    and produces :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and perceived :: "'f \<Rightarrow> bool"
    and attributable :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and recognized :: "'e \<Rightarrow> bool"
  assumes "produces habit act"
      "perceived act"
      "attributable act habit"
      "(\<forall> h f. produces h f \<longrightarrow> perceived f \<longrightarrow> attributable f h \<longrightarrow> recognized h)"
  shows "recognized habit"
  using assms by blast

lemma the_external_object_is_prior_to_the_faculty_in_reflection:
  fixes thing act intellect :: "'e"
    and knownBefore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "knownBefore thing act"
      "knownBefore act intellect"
      "(\<forall> x y z. knownBefore x y \<longrightarrow> knownBefore y z \<longrightarrow> knownBefore x z)"
  shows "knownBefore thing intellect"
  using assms by blast

lemma a_rational_inclination_is_intelligible_to_its_subject:
  fixes mind :: "'e"
    and volition :: "'f"
    and consequentOnIntellect intelligiblyPresent apprehends :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "consequentOnIntellect mind volition"
      "(\<forall> x a. consequentOnIntellect x a \<longrightarrow> intelligiblyPresent x a)"
      "(\<forall> x a. intelligiblyPresent x a \<longrightarrow> apprehends x a)"
  shows "apprehends mind volition"
  using assms by blast

lemma present_natural_cognition_does_not_grasp_a_separate_essence_directly:
  fixes angel :: "'e"
    and directlyGrasped abstractableFromImage separateEssence :: "'e \<Rightarrow> bool"
  assumes "(\<forall> f. directlyGrasped f \<longrightarrow> abstractableFromImage f)"
      "separateEssence angel"
      "(\<forall> f. separateEssence f \<longrightarrow> \<not> abstractableFromImage f)"
  shows "\<not> directlyGrasped angel"
  using assms by blast

lemma further_abstraction_does_not_cross_an_essential_kind_difference:
  fixes matterForm angel :: "'e"
    and kindOf :: "'e \<Rightarrow> 'f"
    and abstractedFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. abstractedFrom x y \<longrightarrow> kindOf x = kindOf y)"
      "kindOf angel \<noteq> kindOf matterForm"
  shows "\<not> abstractedFrom angel matterForm"
  using assms by blast

lemma knowledge_from_creatures_is_later_than_knowledge_of_the_effect:
  fixes created god :: "'e"
    and reachedThrough knownBefore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and firstKnown :: "'e \<Rightarrow> bool"
  assumes "reachedThrough god created"
      "(\<forall> x y. reachedThrough x y \<longrightarrow> knownBefore y x)"
      "(\<forall> x. firstKnown x \<longrightarrow> (\<forall> y. \<not> knownBefore y x))"
  shows "\<not> firstKnown god"
  using assms by blast

lemma separation_allows_understanding_without_the_bodily_image:
  fixes soul :: "'e"
    and separated receivesIntelligibles understands usesOrgan :: "'e \<Rightarrow> bool"
  assumes "separated soul"
      "(\<forall> x. separated x \<longrightarrow> receivesIntelligibles x)"
      "(\<forall> x. receivesIntelligibles x \<longrightarrow> understands x)"
      "(\<forall> x. separated x \<longrightarrow> \<not> usesOrgan x)"
  shows "understands soul \<and> \<not> usesOrgan soul"
  using assms by blast

lemma a_separated_soul_knows_its_peers_differently_from_angels:
  fixes soul peer angel :: "'e"
    and sameGrade exceeds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and adequate deficient :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sameGrade soul peer"
      "exceeds angel soul"
      "(\<forall> x y. sameGrade x y \<longrightarrow> adequate x y)"
      "(\<forall> x y. exceeds y x \<longrightarrow> deficient x y)"
  shows "adequate soul peer \<and> deficient soul angel"
  using assms by blast

lemma general_knowledge_of_natures_can_lack_specific_distinctness:
  fixes natural coveredByLikeness broadlyKnown distinctlyKnown :: "'e \<Rightarrow> bool"
    and kind :: "'e"
  assumes "(\<forall> x. natural x \<longrightarrow> coveredByLikeness x)"
      "(\<forall> x. coveredByLikeness x \<longrightarrow> broadlyKnown x)"
      "natural kind"
      "\<not> distinctlyKnown kind"
  shows "((\<forall> x. natural x \<longrightarrow> broadlyKnown x)) \<and> ((\<exists> x. natural x \<and> \<not> distinctlyKnown x))"
  using assms by blast

lemma some_singulars_are_known_without_a_universal_range_over_them:
  fixes familiar stranger :: "'e"
    and determined known :: "'e \<Rightarrow> bool"
  assumes "determined familiar"
      "\<not> determined stranger"
      "(\<forall> x. known x \<longleftrightarrow> determined x)"
  shows "((\<exists> x. known x)) \<and> \<not> ((\<forall> x. known x))"
  using assms by blast

lemma the_intellectual_component_of_science_survives_separation:
  fixes habit :: "'e"
    and inIntellect losesSubject destroyedByContrary lost :: "'e \<Rightarrow> bool"
  assumes "inIntellect habit"
      "(\<forall> h. inIntellect h \<longrightarrow> \<not> losesSubject h)"
      "(\<forall> h. lost h \<longrightarrow> losesSubject h \<or> destroyedByContrary h)"
      "\<not> destroyedByContrary habit"
  shows "\<not> lost habit"
  using assms by blast

lemma retained_species_support_knowledge_in_a_new_mode:
  fixes species :: "'e"
    and earlier later :: "'f"
    and retainedAcross :: "'e \<Rightarrow> bool"
    and knowableUnder :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and requiresPhantasm :: "'f \<Rightarrow> bool"
  assumes "retainedAcross species"
      "(\<forall> s. retainedAcross s \<longrightarrow> knowableUnder s later)"
      "requiresPhantasm earlier"
      "\<not> requiresPhantasm later"
  shows "knowableUnder species later \<and> earlier \<noteq> later"
  using assms by metis

lemma local_distance_is_irrelevant_to_the_communicated_species:
  fixes near far :: "'e"
    and lightAt :: "'e \<Rightarrow> 'f"
    and accessible :: "'f \<Rightarrow> bool"
  assumes "lightAt near = lightAt far"
      "accessible (lightAt near)"
  shows "accessible (lightAt far)"
  using assms by metis

lemma natural_knowledge_of_earthly_events_requires_a_determining_relation:
  fixes event :: "'e"
    and naturallyKnown determined :: "'e \<Rightarrow> bool"
    and revealed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> e. naturallyKnown e \<longrightarrow> determined e)"
      "\<not> determined event"
      "revealed event"
  shows "\<not> naturallyKnown event \<and> revealed event"
  using assms by blast

end
