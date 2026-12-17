theory Aquinas_Vision
  imports Aquinas_Eternity
begin

lemma desire_to_know_the_first_cause:
  fixes rational :: "'e \<Rightarrow> bool"
    and wonders desiresCause canAttain :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. rational x \<and> wonders x)"
      "(\<forall> x. wonders x \<longrightarrow> desiresCause x)"
      "(\<forall> x. rational x \<longrightarrow> desiresCause x \<longrightarrow> canAttain x)"
  shows "(\<exists> x. rational x \<and> canAttain x)"
  using assms by blast

lemma no_created_species_suffices_for_vision:
  fixes created represents finiteMode :: "'f \<Rightarrow> bool"
    and visionsThrough :: "'f \<Rightarrow> bool"
  assumes "(\<forall> f. created f \<longrightarrow> finiteMode f)"
      "(\<forall> f. finiteMode f \<longrightarrow> \<not> represents f)"
      "(\<forall> f. visionsThrough f \<longrightarrow> represents f)"
  shows "(\<forall> f. created f \<longrightarrow> \<not> visionsThrough f)"
  using assms by blast

lemma bodily_sense_cannot_see_incorporeal_essence:
  fixes god :: "'e"
    and sensory usesOrgan :: "'f \<Rightarrow> bool"
    and perceives :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and corporeal :: "'e \<Rightarrow> bool"
  assumes "(\<forall> f. sensory f \<longrightarrow> usesOrgan f)"
      "(\<forall> f x. usesOrgan f \<longrightarrow> perceives f x \<longrightarrow> corporeal x)"
      "\<not> corporeal god"
  shows "(\<forall> f. sensory f \<longrightarrow> \<not> perceives f god)"
  using assms by blast

lemma no_natural_vision_of_subsistent_being:
  fixes god :: "'e"
    and created participated :: "'e \<Rightarrow> bool"
    and naturallySees outruns :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. created x \<longrightarrow> participated x)"
      "(\<forall> x. participated x \<longrightarrow> outruns god x)"
      "(\<forall> x y. naturallySees x y \<longrightarrow> \<not> outruns y x)"
  shows "(\<forall> x. created x \<longrightarrow> \<not> naturallySees x god)"
  using assms by blast

lemma vision_requires_superadded_light:
  fixes created sees beyond :: "'e \<Rightarrow> bool"
    and gift light :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. created x \<longrightarrow> beyond x)"
      "(\<forall> x. sees x \<longrightarrow> beyond x \<longrightarrow> (\<exists> f. gift x f))"
      "(\<forall> x f. gift x f \<longrightarrow> light x f)"
  shows "(\<forall> x. created x \<longrightarrow> sees x \<longrightarrow> (\<exists> f. gift x f \<and> light x f))"
  using assms by blast

lemma charity_and_degrees_of_vision:
  fixes moreCharity moreDesire moreLight clearerVision :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. moreCharity x y \<longrightarrow> moreDesire x y)"
      "(\<forall> x y. moreDesire x y \<longrightarrow> moreLight x y)"
      "(\<forall> x y. moreLight x y \<longrightarrow> clearerVision x y)"
  shows "(\<forall> x y. moreCharity x y \<longrightarrow> clearerVision x y)"
  using assms by blast

lemma vision_falls_short_of_comprehension:
  fixes created comprehends unlimitedLight :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. created x \<longrightarrow> \<not> unlimitedLight x)"
      "(\<forall> x. comprehends x \<longrightarrow> unlimitedLight x)"
  shows "(\<forall> x. created x \<longrightarrow> \<not> comprehends x)"
  using assms by blast

lemma all_possible_effects_would_comprehend_power:
  fixes created comprehends :: "'e \<Rightarrow> bool"
    and possibleEffect :: "'f \<Rightarrow> bool"
    and seen :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. ((\<forall> f. possibleEffect f \<longrightarrow> seen x f)) \<longrightarrow> comprehends x)"
      "(\<forall> x. created x \<longrightarrow> \<not> comprehends x)"
  shows "(\<forall> x. created x \<longrightarrow> (\<exists> f. possibleEffect f \<and> \<not> seen x f))"
  using assms by blast

lemma things_seen_in_the_word_share_one_medium:
  fixes essence :: "'f"
    and seenInWord :: "'e \<Rightarrow> bool"
    and medium likenessIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and joined :: "'f \<Rightarrow> bool"
  assumes "joined essence"
      "(\<forall> x. seenInWord x \<longrightarrow> likenessIn x essence)"
      "(\<forall> x f. likenessIn x f \<longrightarrow> joined f \<longrightarrow> medium x f)"
  shows "(\<forall> x. seenInWord x \<longrightarrow> medium x essence)"
  using assms by blast

lemma objects_seen_together_in_the_word:
  fixes essence :: "'f"
    and seen :: "'e \<Rightarrow> bool"
    and throughForm :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and simultaneous :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. seen x \<longrightarrow> throughForm x essence)"
      "(\<forall> f x y. throughForm x f \<longrightarrow> throughForm y f \<longrightarrow> simultaneous x y)"
  shows "(\<forall> x y. seen x \<longrightarrow> seen y \<longrightarrow> simultaneous x y)"
  using assms by blast

lemma ordinary_embodied_mode_excludes_vision:
  fixes ordinary sees :: "'e \<Rightarrow> bool"
    and uses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and material :: "'f \<Rightarrow> bool"
    and adequate :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. ordinary x \<longrightarrow> sees x \<longrightarrow> (\<exists> f. material f \<and> uses x f \<and> adequate f))"
      "(\<forall> f. material f \<longrightarrow> \<not> adequate f)"
  shows "(\<forall> x. ordinary x \<longrightarrow> \<not> sees x)"
  using assms by blast

lemma natural_knowledge_from_sensible_effects:
  fixes god effect :: "'e"
    and perceived inadequate :: "'e \<Rightarrow> bool"
    and causeOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and knownToExist knownByEssence :: "'e \<Rightarrow> bool"
  assumes "perceived effect"
      "causeOf god effect"
      "(\<forall> c e. perceived e \<longrightarrow> causeOf c e \<longrightarrow> knownToExist c)"
      "inadequate effect"
      "knownByEssence god \<longrightarrow> \<not> inadequate effect"
  shows "knownToExist god \<and> \<not> knownByEssence god"
  using assms by blast

lemma revealed_signs_extend_what_is_known:
  fixes naturallyKnown knownByGrace :: "'e \<Rightarrow> bool"
    and signOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and revealedSign :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. naturallyKnown x \<longrightarrow> knownByGrace x)"
      "(\<exists> f x. revealedSign f \<and> signOf f x \<and> \<not> naturallyKnown x)"
      "(\<forall> f x. revealedSign f \<longrightarrow> signOf f x \<longrightarrow> knownByGrace x)"
  shows "((\<forall> x. naturallyKnown x \<longrightarrow> knownByGrace x)) \<and> ((\<exists> x. knownByGrace x \<and> \<not> naturallyKnown x))"
  using assms by blast

end
