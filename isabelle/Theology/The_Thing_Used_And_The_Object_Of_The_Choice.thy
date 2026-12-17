theory The_Thing_Used_And_The_Object_Of_The_Choice
  imports Moral_Goodness
begin

lemma the_same_good_thing_can_be_suited_to_one_use_and_unsuited_to_another:
  fixes thing :: "'thing"
    and ownUse takingAnothers :: "'act"
    and objectOf :: "'act \<Rightarrow> 'thing"
    and goodInItself :: "'thing \<Rightarrow> bool"
    and fits :: "'thing \<Rightarrow> 'act \<Rightarrow> bool"
  assumes object: "objectOf ownUse = thing \<and> objectOf takingAnothers = thing"
    and good: "goodInItself thing"
    and fitting: "fits thing ownUse"
    and illUsed: "\<not> fits thing takingAnothers"
  shows "ownUse \<noteq> takingAnothers \<and> \<not> ((\<forall> a. goodInItself (objectOf a) \<longrightarrow> fits (objectOf a) a))"
using assms by metis

lemma different_formal_objects_can_distinguish_acts_involving_the_same_material_thing:
  fixes use take :: "'act"
    and material :: "'act \<Rightarrow> 'thing"
    and formalObject :: "'act \<Rightarrow> 'object"
    and species :: "'act \<Rightarrow> 'kind"
    and specifies :: "'object \<Rightarrow> 'kind"
  assumes sameThing: "material use = material take"
    and formal: "(\<forall> a. species a = specifies (formalObject a))"
    and difference: "specifies (formalObject use) \<noteq> specifies (formalObject take)"
  shows "material use = material take \<and> species use \<noteq> species take"
using assms by metis

lemma hoseas_worshippers_and_what_they_love_supply_a_case_of_malformation_by_an_object:
  fixes worshipper :: "'person"
    and idol :: "'object"
    and loves :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
    and worship :: "'person \<Rightarrow> 'object \<Rightarrow> 'act"
    and abominable :: "'person \<Rightarrow> bool"
    and disordered :: "'act \<Rightarrow> bool"
  assumes history: "loves worshipper idol \<and> abominable worshipper"
    and moralGround: "(\<forall> p obj. loves p obj \<longrightarrow> abominable p \<longrightarrow> disordered (worship p obj))"
  shows "(\<exists> p obj. loves p obj \<and> disordered (worship p obj))"
using assms by metis

lemma a_fitting_object_gives_the_first_goodness_and_an_unfitting_object_a_specific_defect:
  fixes ownUse wrongfulTaking :: "'act"
    and objectOf :: "'act \<Rightarrow> 'object"
    and specifies :: "'object \<Rightarrow> 'kind"
    and kind :: "'act \<Rightarrow> 'kind"
    and fitting :: "'kind \<Rightarrow> bool"
    and own anothers :: "'object"
  assumes how: "(\<forall> a. kind a = specifies (objectOf a))"
    and uses: "objectOf ownUse = own"
    and takes: "objectOf wrongfulTaking = anothers"
    and suitable: "fitting (specifies own)"
    and unsuitable: "\<not> fitting (specifies anothers)"
  shows "fitting (kind ownUse) \<and> \<not> fitting (kind wrongfulTaking)"
proof -
  have good: "fitting (kind ownUse)"
    by (rule object_gives_first_moral_determination[where a=ownUse and object=objectOf and fromObject=specifies and ownGood=own and suitable=fitting and species=kind, OF uses how suitable])
  show ?thesis using good how takes unsuitable by metis
qed

lemma food_can_be_the_object_before_it_is_the_effect_of_assimilation:
  fixes before after :: "'stage"
    and food :: "'object"
    and operatesOn produced :: "'stage \<Rightarrow> 'object \<Rightarrow> bool"
  assumes matter: "operatesOn before food"
    and unaltered: "\<not> produced before food"
    and assimilated: "produced after food"
  shows "before \<noteq> after \<and> \<not> ((\<forall> t obj. operatesOn t obj \<longrightarrow> produced t obj))"
using assms by metis

lemma an_operations_proportion_to_its_result_can_be_present_before_the_result_exists:
  fixes act :: "'act"
    and goal :: "'result"
    and apt :: "'act \<Rightarrow> 'result \<Rightarrow> bool"
    and goodResult realized :: "'result \<Rightarrow> bool"
    and goodInThisRespect :: "'act \<Rightarrow> bool"
  assumes capacity: "apt act goal"
    and endGood: "goodResult goal"
    and future: "\<not> realized goal"
    and proportion: "(\<forall> a. ((\<exists> e. apt a e \<and> goodResult e)) \<longrightarrow> goodInThisRespect a)"
  shows "goodInThisRespect act \<and> \<not> ((\<forall> a e. apt a e \<longrightarrow> goodInThisRespect a \<longrightarrow> realized e))"
using assms by metis

lemma the_desirable_object_can_move_appetite_without_having_been_produced_by_its_act:
  fixes desirable :: "'object"
    and pursuit :: "'act"
    and elicits :: "'object \<Rightarrow> 'act \<Rightarrow> bool"
    and product :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes attraction: "elicits desirable pursuit"
    and priorGood: "\<not> product pursuit desirable"
  shows "\<not> ((\<forall> obj a. elicits obj a \<longrightarrow> product a obj))"
using assms by metis

end
