theory Aquinas_DisagreementOverTheDivineName
  imports Aquinas_NamesOfNatureAndParticipation
begin

lemma a_genuine_contradiction_over_an_idol_requires_one_sense_in_the_two_competing_assertions:
  fixes yes no :: "'kind"
    and contradict sameSense :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "contradict yes no"
    "\<forall> p q. contradict p q \<longrightarrow> sameSense p q"
  shows "sameSense yes no"
  using assms by auto

lemma the_argument_from_mistaken_happiness_transfers_single_sense_from_a_predication_to_a_description_of_an_opinion:
  fixes bliss deity :: "'kind"
    and sameAcrossDisputants sameAcrossUses :: "'kind \<Rightarrow> bool"
  assumes "sameAcrossDisputants bliss"
    "sameAcrossDisputants bliss \<longrightarrow> sameAcrossDisputants deity"
    "\<forall> k. sameAcrossDisputants k \<longrightarrow> sameAcrossUses k"
  shows "sameAcrossUses deity"
  using assms by auto

lemma matching_descriptions_of_omnipotence_can_ground_a_shared_intended_sense_in_a_dispute:
  fixes first second :: "'person"
    and description :: "'kind"
    and meaning intended :: "'person \<Rightarrow> 'kind"
  assumes "intended first = description \<and> intended second = description"
    "\<forall> p. meaning p = intended p"
  shows "meaning first = meaning second"
  using assms(1) assms(2)[rule_format, of first] assms(2)[rule_format, of second] by simp

lemma the_painted_animal_excludes_an_identical_definition_without_settling_pure_equivocation:
  fixes original picture :: "'kind"
    and living :: "'kind \<Rightarrow> bool"
    and sameDefinition :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "living original \<and> \<not> living picture"
    "\<forall> x y. sameDefinition x y \<longrightarrow> living x \<longrightarrow> living y"
  shows "\<not> sameDefinition original picture"
  using assms by auto

lemma the_contrary_requires_full_knowledge_of_the_divine_nature_as_a_condition_of_intending_the_divine_name:
  fixes worshipper disputant :: "'person"
    and knowsEssence signifiesDeity :: "'person \<Rightarrow> bool"
  assumes "\<not> knowsEssence worshipper"
    "signifiesDeity disputant"
    "\<forall> p. signifiesDeity p \<longrightarrow> knowsEssence p"
  shows "signifiesDeity disputant \<and> \<not> signifiesDeity worshipper"
  using assms by auto

lemma derivative_uses_of_god_include_the_primary_sense_without_being_identical_to_it:
  fixes trueGod shared supposed :: "'kind"
    and includesSense resembles heldFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "resembles shared trueGod"
    "heldFor supposed trueGod"
    "\<forall> x y. resembles x y \<longrightarrow> includesSense x y"
    "\<forall> x y. heldFor x y \<longrightarrow> includesSense x y"
    "shared \<noteq> trueGod \<and> supposed \<noteq> trueGod"
  shows "(includesSense shared trueGod \<and> shared \<noteq> trueGod) \<and> (includesSense supposed trueGod \<and> supposed \<noteq> trueGod)"
  using participation_and_opinion_refer_to_the_primary_sense[where primary=trueGod and participated=shared and supposed=supposed and containsSense=includesSense and likeness=resembles and belief=heldFor, OF assms(1,2,3,4)] assms(5) by blast

lemma a_false_predication_and_a_true_report_of_that_predication_can_concern_the_same_idol:
  fixes idol :: "'person"
    and believedDivine divineActually calledAccordingToOpinion :: "'person \<Rightarrow> bool"
  assumes "believedDivine idol"
    "\<not> divineActually idol"
    "\<forall> p. calledAccordingToOpinion p \<longleftrightarrow> believedDivine p"
  shows "calledAccordingToOpinion idol \<and> \<not> divineActually idol"
  using assms by auto

lemma agreement_on_the_term_in_the_second_and_third_objections_does_not_identify_all_its_uses:
  fixes affirmation denial report :: "'kind"
    and sense :: "'kind \<Rightarrow> 'kind"
  assumes "sense affirmation = sense denial"
    "sense report \<noteq> sense affirmation"
  shows "(\<exists> x y. sense x = sense y) \<and> \<not> (\<forall> x y. sense x = sense y)"
  using assms by auto

lemma the_broad_aristotelian_classification_can_include_a_picture_related_to_its_original:
  fixes painted realAnimal :: "'kind"
    and signifiesByReference :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and equalDefinition pureEquivocation :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "signifiesByReference painted realAnimal"
    "\<not> equalDefinition painted realAnimal"
    "\<forall> x y. pureEquivocation x y \<longrightarrow> \<not> signifiesByReference x y"
  shows "\<not> equalDefinition painted realAnimal \<and> \<not> pureEquivocation painted realAnimal"
  using assms by auto

lemma a_shared_effect_derived_description_can_be_intended_without_either_speaker_knowing_the_divine_essence:
  fixes first second :: "'person"
    and account :: "'kind"
    and grasps usesMeaning :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and knowsEssence :: "'person \<Rightarrow> bool"
  assumes "grasps first account \<and> grasps second account"
    "\<not> knowsEssence first \<and> \<not> knowsEssence second"
    "\<forall> p k. grasps p k \<longrightarrow> usesMeaning p k"
  shows "(usesMeaning first account \<and> usesMeaning second account) \<and> \<not> (\<forall> p. usesMeaning p account \<longrightarrow> knowsEssence p)"
  using assms by auto

end
