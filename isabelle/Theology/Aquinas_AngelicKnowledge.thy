theory Aquinas_AngelicKnowledge
  imports Aquinas_AngelicNature
begin

lemma a_created_intellect_is_not_subsistent_intellection:
  fixes angel god :: "'e"
    and substance operation :: "'e \<Rightarrow> 'f"
    and subsistentIntellect :: "'e \<Rightarrow> bool"
  assumes "angel \<noteq> god"
      "(\<forall> x. substance x = operation x \<longrightarrow> subsistentIntellect x)"
      "(\<forall> x. subsistentIntellect x \<longrightarrow> x = god)"
  shows "substance angel \<noteq> operation angel"
  using assms by blast

lemma bounded_created_existence_and_intentional_scope:
  fixes angel :: "'e"
    and being understanding :: "'e \<Rightarrow> 'f"
    and openInScope :: "'f \<Rightarrow> bool"
  assumes "openInScope (understanding angel)"
      "\<not> openInScope (being angel)"
  shows "understanding angel \<noteq> being angel"
  using assms by metis

lemma distinct_acts_distinguish_essence_and_power:
  fixes essence capacity :: "'e"
    and being intellection :: "'f"
    and actualization :: "'e \<Rightarrow> 'f"
  assumes "actualization essence = being"
      "actualization capacity = intellection"
      "being \<noteq> intellection"
  shows "essence \<noteq> capacity"
  using assms by metis

lemma the_human_distinction_of_agent_and_possible_intellect:
  fixes angel :: "'e"
    and needsAbstraction needsReception objectsMerelyPotential naturallyLacksSpecies :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. needsAbstraction x \<longrightarrow> objectsMerelyPotential x)"
      "(\<forall> x. needsReception x \<longrightarrow> naturallyLacksSpecies x)"
      "\<not> objectsMerelyPotential angel \<and> \<not> naturallyLacksSpecies angel"
  shows "\<not> needsAbstraction angel \<and> \<not> needsReception angel"
  using assms by blast

lemma no_angelic_sensory_power_operating_through_an_organ:
  fixes angel :: "'e"
    and sensory :: "'f \<Rightarrow> bool"
    and belongsTo organIn :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> f x. sensory f \<longrightarrow> belongsTo f x \<longrightarrow> organIn f x)"
      "(\<forall> f. \<not> organIn f angel)"
  shows "(\<forall> f. sensory f \<longrightarrow> \<not> belongsTo f angel)"
  using assms by blast

lemma one_finite_essence_cannot_represent_every_object:
  fixes essence :: "'f"
    and known :: "'e \<Rightarrow> bool"
    and adequate :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and knownThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> x. known x \<and> \<not> adequate essence x)"
      "(\<forall> x f. knownThrough x f \<longrightarrow> adequate f x)"
      "(\<forall> x. known x \<longrightarrow> (\<exists> f. knownThrough x f))"
  shows "(\<exists> x f. knownThrough x f \<and> f \<noteq> essence)"
  using assms by blast

lemma connatural_species_without_sensory_abstraction:
  fixes angel :: "'e"
    and naturalForm abstracted connatural :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and needsSense :: "'e \<Rightarrow> bool"
  assumes "(\<forall> f. naturalForm f angel \<longrightarrow> abstracted f angel \<or> connatural f angel)"
      "(\<forall> f. abstracted f angel \<longrightarrow> needsSense angel)"
      "\<not> needsSense angel"
  shows "(\<forall> f. naturalForm f angel \<longrightarrow> connatural f angel)"
  using assms by blast

lemma a_more_universal_species_can_cover_multiple_objects:
  fixes a b :: "'e"
    and broad narrowA narrowB :: "'f"
    and represents :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and narrower :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "narrower narrowA broad \<and> narrower narrowB broad"
      "represents narrowA a \<and> represents narrowB b"
      "(\<forall> n u x. narrower n u \<longrightarrow> represents n x \<longrightarrow> represents u x)"
  shows "represents broad a \<and> represents broad b"
  using assms by blast

lemma an_immaterial_subsistent_form_knows_itself:
  fixes angel :: "'e"
    and ownForm :: "'e \<Rightarrow> 'f"
    and actuallyIntelligible presentIn knowsThrough :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actuallyIntelligible (ownForm angel) angel"
      "presentIn (ownForm angel) angel"
      "(\<forall> f x. actuallyIntelligible f x \<longrightarrow> presentIn f x \<longrightarrow> knowsThrough f x)"
  shows "knowsThrough (ownForm angel) angel"
  using assms by blast

lemma one_angel_knows_another_through_an_impressed_species:
  fixes a b :: "'e"
    and angel :: "'e \<Rightarrow> bool"
    and speciesOf :: "'e \<Rightarrow> 'f"
    and impressedIn represents :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and knows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. angel x \<longrightarrow> angel y \<longrightarrow> impressedIn (speciesOf y) x)"
      "(\<forall> x. angel x \<longrightarrow> represents (speciesOf x) x)"
      "(\<forall> f x y. impressedIn f x \<longrightarrow> represents f y \<longrightarrow> knows x y)"
  shows "angel a \<longrightarrow> angel b \<longrightarrow> knows a b"
  using assms by blast

lemma natural_knowledge_of_god_by_created_likeness:
  fixes angel god :: "'e"
    and ownForm :: "'f"
    and knowsThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and images :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and reachesByLikeness :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "knowsThrough angel ownForm"
      "images ownForm god"
      "(\<forall> x f y. knowsThrough x f \<longrightarrow> images f y \<longrightarrow> reachesByLikeness x y)"
  shows "reachesByLikeness angel god"
  using assms by blast

lemma immaterial_knowledge_of_material_objects:
  fixes material :: "'e \<Rightarrow> bool"
    and speciesOf :: "'e \<Rightarrow> 'f"
    and intelligibleForAngel :: "'f \<Rightarrow> bool"
    and represents :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. material x \<longrightarrow> represents (speciesOf x) x)"
      "(\<forall> x. material x \<longrightarrow> intelligibleForAngel (speciesOf x))"
  shows "(\<forall> x. material x \<longrightarrow> (\<exists> f. intelligibleForAngel f \<and> represents f x))"
  using assms by blast

lemma impressed_species_disclose_individuating_features:
  fixes individual :: "'e \<Rightarrow> bool"
    and formOf :: "'e \<Rightarrow> 'f"
    and presentsMatter presentsForm :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and knownSingularly :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. individual x \<longrightarrow> presentsMatter (formOf x) x \<and> presentsForm (formOf x) x)"
      "(\<forall> f x. presentsMatter f x \<longrightarrow> presentsForm f x \<longrightarrow> knownSingularly x)"
  shows "(\<forall> x. individual x \<longrightarrow> knownSingularly x)"
  using assms by blast

lemma future_contingents_and_knowledge_by_causes:
  fixes naturalFutureCertain knowsInCause fixedByCause seesAsPresent :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. naturalFutureCertain x \<longrightarrow> (knowsInCause x \<and> fixedByCause x) \<or> seesAsPresent x)"
      "(\<forall> x. \<not> seesAsPresent x)"
  shows "(\<forall> x. \<not> fixedByCause x \<longrightarrow> \<not> naturalFutureCertain x)"
  using assms by blast

lemma signs_of_thought_and_unmanifested_free_thought:
  fixes readsNaturally signOf knowsWillDirectly :: "'e \<Rightarrow> bool"
  assumes "(\<forall> t. readsNaturally t \<longrightarrow> signOf t \<or> knowsWillDirectly t)"
      "(\<forall> t. \<not> knowsWillDirectly t)"
  shows "(\<forall> t. \<not> signOf t \<longrightarrow> \<not> readsNaturally t)"
  using assms by blast

lemma graced_disclosure_of_hidden_mysteries:
  fixes angel :: "'e"
    and mystery :: "'f"
    and naturallyKnown disclosed knownByGrace :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> naturallyKnown angel mystery"
      "disclosed angel mystery"
      "(\<forall> a f. disclosed a f \<longrightarrow> knownByGrace a f)"
  shows "knownByGrace angel mystery \<and> \<not> naturallyKnown angel mystery"
  using assms by blast

lemma habitual_science_and_uninterrupted_vision:
  fixes word :: "'e"
    and blessed :: "'t \<Rightarrow> bool"
    and possessed considered :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "(\<forall> t. blessed t \<longrightarrow> considered word t)"
      "(\<forall> x t. considered x t \<longrightarrow> possessed x t)"
  shows "(\<forall> t. blessed t \<longrightarrow> possessed word t \<and> considered word t)"
  using assms by blast

lemma one_form_can_unite_several_objects_in_an_act:
  fixes word :: "'f"
    and inWord :: "'e \<Rightarrow> bool"
    and through :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and actOf :: "'f \<Rightarrow> 'g"
    and seenInAct :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "(\<forall> x. inWord x \<longrightarrow> through x word)"
      "(\<forall> x f. through x f \<longrightarrow> seenInAct x (actOf f))"
  shows "(\<forall> x y. inWord x \<longrightarrow> inWord y \<longrightarrow> (\<exists> a. seenInAct x a \<and> seenInAct y a))"
  using assms by blast

lemma principles_contain_conclusions_without_acquisition_by_discourse:
  fixes follows seenInPrinciple unknownUntilInference :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. follows x \<longrightarrow> seenInPrinciple x)"
      "(\<forall> x. seenInPrinciple x \<longrightarrow> \<not> unknownUntilInference x)"
  shows "(\<forall> x. follows x \<longrightarrow> \<not> unknownUntilInference x)"
  using assms by blast

lemma simple_intuition_of_complex_truths:
  fixes thing :: "'e"
    and properAccount :: "'f"
    and seesEssence :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and determinesComplex :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and knownWithoutComposition :: "'e \<Rightarrow> bool"
  assumes "seesEssence thing properAccount"
      "determinesComplex properAccount thing"
      "(\<forall> x f. seesEssence x f \<longrightarrow> determinesComplex f x \<longrightarrow> knownWithoutComposition x)"
  shows "knownWithoutComposition thing"
  using assms by blast

lemma natural_competence_does_not_warrant_a_supernatural_denial:
  fixes naturallyFollows warrantedNaturally supernatural :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. warrantedNaturally x \<longrightarrow> naturallyFollows x)"
      "(\<forall> x. supernatural x \<longrightarrow> \<not> naturallyFollows x)"
  shows "(\<forall> x. supernatural x \<longrightarrow> \<not> warrantedNaturally x)"
  using assms by blast

lemma morning_and_evening_knowledge_of_one_creature:
  fixes x :: "'e"
    and exemplar ownNature :: "'f"
    and originates terminates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and morning evening :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "originates x exemplar"
      "terminates x ownNature"
      "(\<forall> a f. originates a f \<longrightarrow> morning a f)"
      "(\<forall> a f. terminates a f \<longrightarrow> evening a f)"
  shows "morning x exemplar \<and> evening x ownNature"
  using assms by blast

lemma distinguishing_acts_by_their_cognitive_media:
  fixes morning evening :: "'e"
    and medium :: "'e \<Rightarrow> 'f"
    and word innate :: "'f"
  assumes "medium morning = word"
      "medium evening = innate"
      "word \<noteq> innate"
  shows "morning \<noteq> evening"
  using assms by metis

end
