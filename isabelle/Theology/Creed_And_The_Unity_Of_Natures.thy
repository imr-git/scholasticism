theory Creed_And_The_Unity_Of_Natures
  imports Personal_Union Parts_And_First_Cause
begin

lemma a_single_subsisting_word_does_not_identify_the_natures_he_bears:
  fixes word :: "'bearer"
    and divine human :: "'essence"
    and bears :: "'bearer \<Rightarrow> 'essence \<Rightarrow> bool"
  assumes eternal: "bears word divine"
    and assumption: "bears word human"
    and preserved: "divine \<noteq> human"
  shows "((\<exists> b. bears b divine \<and> bears b human)) \<and> \<not> ((\<forall> b n m. bears b n \<longrightarrow> bears b m \<longrightarrow> n = m))"
using assms by blast

lemma the_creeds_analogy_needs_an_extra_premise_to_transport_formal_composition:
  fixes human christ :: "'case"
    and singleBearer combinedEssence :: "'case \<Rightarrow> bool"
    and likeInSubject :: "'case \<Rightarrow> 'case \<Rightarrow> bool"
  assumes creed: "singleBearer human \<and> singleBearer christ \<and> likeInSubject human christ"
    and animation: "combinedEssence human"
    and distinct: "\<not> combinedEssence christ"
  shows "(singleBearer human \<and> singleBearer christ) \<and> \<not> ((\<forall> a b. likeInSubject a b \<longrightarrow> combinedEssence a \<longrightarrow> combinedEssence b))"
using assms by blast

lemma a_formal_constituent_would_require_a_prior_principle_that_the_word_excludes:
  fixes word soul :: "'entity"
    and material formedPart potency participates :: "'entity \<Rightarrow> bool"
    and prior :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
  assumes matter: "(\<forall> x. material x \<longrightarrow> potency x)"
    and actFirst: "(\<forall> x. potency x \<longrightarrow> (\<exists> a. prior a x))"
    and formRule: "(\<forall> x. formedPart x \<longrightarrow> participates x)"
    and essenceFirst: "(\<forall> x. participates x \<longrightarrow> (\<exists> a. prior a x))"
    and first: "\<not> (\<exists> a. prior a word)"
    and animates: "formedPart soul"
  shows "\<not> material word \<and> \<not> formedPart word \<and> soul \<noteq> word"
proof -
  have h: "\<not> material word \<and> \<not> formedPart word"
    by (rule firstness_excludes_material_and_participated_formal_constituency[where potency=potency and participates=participates and prior=prior])
       (use assms in blast)+
  with animates show ?thesis by blast
qed

lemma a_preserved_characteristic_blocks_the_inference_from_deified_flesh_to_conversion:
  fixes flesh divine :: "'essence"
    and word :: "'person"
    and proper :: "'essence \<Rightarrow> bool"
    and belongs :: "'essence \<Rightarrow> 'person \<Rightarrow> bool"
    and deified incarnate :: "'essence \<Rightarrow> bool"
  assumes ofWord: "belongs flesh word"
    and names: "(belongs flesh word \<longrightarrow> deified flesh) \<and> (belongs flesh word \<longrightarrow> incarnate divine)"
    and retained: "proper flesh"
    and difference: "\<not> proper divine"
  shows "(deified flesh \<and> incarnate divine) \<and> flesh \<noteq> divine \<and> \<not> ((\<forall> x y. deified x \<longrightarrow> incarnate y \<longrightarrow> x = y))"
using assms by metis

lemma order_preserves_the_actual_stones_while_art_gives_the_house_its_configuration:
  fixes stone timber :: "'part"
    and house :: "'whole"
    and actualIn :: "'part \<Rightarrow> 'whole \<Rightarrow> bool"
    and artificial intrinsic :: "'whole \<Rightarrow> bool"
  assumes materials: "actualIn stone house \<and> actualIn timber house"
    and several: "stone \<noteq> timber"
    and craft: "artificial house"
    and origin: "(\<forall> w. artificial w \<longrightarrow> \<not> intrinsic w)"
  shows "((\<exists> x y. actualIn x house \<and> actualIn y house \<and> x \<noteq> y)) \<and> \<not> intrinsic house"
using assms by blast

lemma a_mixture_or_an_overwhelming_ingredient_fails_one_of_the_two_kinships:
  fixes result father mother :: "'essence"
    and mixed overwhelmed :: "bool"
  assumes newKind: "mixed \<longrightarrow> result \<noteq> father \<and> result \<noteq> mother"
    and dominates: "overwhelmed \<longrightarrow> result = father"
    and distinct: "father \<noteq> mother"
    and motherhood: "result = mother"
  shows "\<not> mixed \<and> \<not> overwhelmed"
proof -
  have noMix: "\<not> mixed" using mixture_loses_consubstantiality[where mixed=mixed and result=result and father=father and mother=mother] newKind motherhood by blast
  with assms show ?thesis by metis
qed

lemma a_communicable_third_species_would_allow_distinct_possible_bearers_of_christhood:
  fixes first second :: "'possiblesubject"
    and hasKind isChrist :: "'possiblesubject \<Rightarrow> bool"
  assumes distinct: "first \<noteq> second"
    and instances: "hasKind first \<and> hasKind second"
    and sufficient: "(\<forall> x. hasKind x \<longrightarrow> isChrist x)"
  shows "(isChrist first \<and> isChrist second) \<and> \<not> ((\<forall> x y. isChrist x \<longrightarrow> isChrist y \<longrightarrow> x = y))"
using assms by blast

lemma the_three_objections_reach_one_nature_only_on_their_respective_additional_premises:
  fixes cyrilsFormula commonBearer mutualNames animation merged converts :: "bool"
  assumes cyril: "cyrilsFormula"
    and creed: "commonBearer"
    and humanExample: "animation"
    and damascene: "mutualNames"
  shows "( (cyrilsFormula \<longrightarrow> merged) \<longrightarrow> merged) \<and> ((commonBearer \<longrightarrow> animation \<longrightarrow> merged) \<longrightarrow> merged) \<and> ((mutualNames \<longrightarrow> converts) \<longrightarrow> (converts \<longrightarrow> merged) \<longrightarrow> merged)"
using assms by blast

end
