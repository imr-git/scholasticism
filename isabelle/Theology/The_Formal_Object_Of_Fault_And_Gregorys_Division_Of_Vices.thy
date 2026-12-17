theory The_Formal_Object_Of_Fault_And_Gregorys_Division_Of_Vices
  imports Moral_Sin_Species Omission_Voluntary_Control_And_The_Two_Rules_Of_Action
begin

lemma an_ordering_by_ends_can_undermine_classification_by_objects_only_if_the_two_classifications_differ:
  fixes wrong :: "'a"
    and byEnd byObject actualKind :: "'a \<Rightarrow> 'k"
  assumes "actualKind wrong = byEnd wrong"
    "byEnd wrong \<noteq> byObject wrong"
  shows "actualKind wrong \<noteq> byObject wrong"
  using assms by metis

lemma the_end_sought_by_the_will_can_be_its_object_and_thus_give_one_classification_under_both_descriptions:
  fixes act :: "'a"
    and endOf objectOf :: "'a \<Rightarrow> 'o"
    and kind :: "'o \<Rightarrow> 'k"
  assumes "\<forall> a. objectOf a = endOf a"
  shows "kind (objectOf act) = kind (endOf act)"
  using assms by metis

lemma the_rule_for_specifying_a_privation_by_its_opposite_applies_to_fault_only_under_the_pure_privation_description:
  fixes fault :: "'a"
    and purePrivation namedByOpposite :: "'a \<Rightarrow> bool"
  assumes "purePrivation fault"
    "\<forall> a. purePrivation a \<longrightarrow> namedByOpposite a"
  shows "namedByOpposite fault"
  using assms by blast

lemma classification_by_opposed_virtues_and_by_objects_can_agree_because_the_virtues_are_themselves_distinguished_by_objects:
  fixes x y :: "'a"
    and opposingVirtue :: "'a \<Rightarrow> 'v"
    and objectOf :: "'a \<Rightarrow> 'o"
    and virtueObject :: "'v \<Rightarrow> 'o"
  assumes "\<forall> a. objectOf a = virtueObject (opposingVirtue a)"
    "objectOf x \<noteq> objectOf y"
  shows "opposingVirtue x \<noteq> opposingVirtue y"
  using assms by metis

lemma a_material_object_test_would_separate_pride_in_spiritual_and_bodily_goods_even_when_the_formal_aim_is_shared:
  fixes bodily spiritual :: "'a"
    and matter :: "'a \<Rightarrow> 'o"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "matter bodily \<noteq> matter spiritual"
    "kind bodily = kind spiritual"
  shows "\<not> (\<forall> x y. kind x = kind y \<longrightarrow> matter x = matter y)"
  using assms by blast

lemma diverse_material_objects_can_share_the_formal_aim_of_excellence_or_of_abundance_for_use:
  fixes spiritual bodily :: "'a"
    and matter :: "'a \<Rightarrow> 'm"
    and aim :: "'a \<Rightarrow> 'o"
    and speciesOfAim :: "'o \<Rightarrow> 'k"
  assumes "matter spiritual \<noteq> matter bodily"
    "aim spiritual = aim bodily"
  shows "(matter spiritual \<noteq> matter bodily \<and> speciesOfAim (aim spiritual) = speciesOfAim (aim bodily)) \<and> \<not> (\<forall> x y. aim x = aim y \<longrightarrow> matter x = matter y)"
  using assms by metis

lemma the_difference_of_objects_carries_through_the_word_deed_or_desire_classification_of_fault:
  fixes x y :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and speciesOf :: "'a \<Rightarrow> 'k"
  assumes "objectOf x \<noteq> objectOf y"
    "\<forall> a b. speciesOf a = speciesOf b \<longrightarrow> objectOf a = objectOf b"
  shows "speciesOf x \<noteq> speciesOf y"
  using assms by blast

lemma one_shared_disorder_does_not_identify_the_species_of_two_acts_with_different_chosen_formal_objects:
  fixes x y :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and speciesOf :: "'a \<Rightarrow> 'k"
    and disordered :: "'a \<Rightarrow> bool"
  assumes "disordered x \<and> disordered y"
    "objectOf x \<noteq> objectOf y"
    "\<forall> a b. speciesOf a = speciesOf b \<longrightarrow> objectOf a = objectOf b"
  shows "(disordered x \<and> disordered y) \<and> speciesOf x \<noteq> speciesOf y"
proof -
  note species = the_chosen_object_distinguishes_sins_in_species[where objectOf=objectOf and species=speciesOf and x=x and y=y, OF assms(2,3)]
  from assms(1) species show ?thesis by (rule conjI)
qed

lemma taking_works_of_the_flesh_in_galatians_as_a_technical_definition_would_classify_even_idolatry_as_carnal:
  fixes idolatry :: "'a"
    and calledWorkOfFlesh technicallyCarnal :: "'a \<Rightarrow> bool"
  assumes "calledWorkOfFlesh idolatry"
    "\<forall> a. calledWorkOfFlesh a \<longrightarrow> technicallyCarnal a"
  shows "technicallyCarnal idolatry"
  using assms by blast

lemma flesh_as_the_whole_person_turned_toward_self_has_a_wider_extension_than_bodily_pleasure:
  fixes vainglory :: "'a"
    and accordingToSelf broadFlesh bodilyPleasure technicalCarnal :: "'a \<Rightarrow> bool"
  assumes "accordingToSelf vainglory \<and> \<not> bodilyPleasure vainglory"
    "\<forall> a. accordingToSelf a \<longrightarrow> broadFlesh a"
    "\<forall> a. technicalCarnal a \<longrightarrow> bodilyPleasure a"
  shows "(broadFlesh vainglory \<and> \<not> technicalCarnal vainglory) \<and> \<not> (\<forall> a. broadFlesh a \<longrightarrow> technicalCarnal a)"
  using assms by blast

lemma romans_language_of_living_according_to_flesh_yields_a_universal_carnal_class_only_under_the_wide_identification:
  fixes fault broadFlesh technicalCarnal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> broadFlesh a"
    "\<forall> a. broadFlesh a \<longrightarrow> technicalCarnal a"
  shows "\<forall> a. fault a \<longrightarrow> technicalCarnal a"
  using assms by blast

lemma classifying_from_the_rational_source_of_consent_would_make_every_consented_bodily_fault_spiritual:
  fixes act :: "'a"
    and carnal rationalConsent spiritual :: "'a \<Rightarrow> bool"
  assumes "carnal act"
    "\<forall> a. carnal a \<longrightarrow> rationalConsent a"
    "\<forall> a. rationalConsent a \<longrightarrow> spiritual a"
  shows "carnal act \<and> spiritual act"
  using assms by blast

lemma the_rational_source_of_consent_and_the_bodily_pleasure_that_completes_the_act_can_belong_to_one_case:
  fixes act :: "'a"
    and rationalConsent bodilyCompletion carnal :: "'a \<Rightarrow> bool"
  assumes "rationalConsent act \<and> bodilyCompletion act"
    "\<forall> a. bodilyCompletion a \<longrightarrow> carnal a"
  shows "(rationalConsent act \<and> carnal act) \<and> \<not> (\<forall> a. rationalConsent a \<longrightarrow> \<not> carnal a)"
  using assms by blast

lemma making_pauls_description_of_sin_against_ones_body_exhaust_the_carnal_class_would_exclude_the_separately_listed_case_of_avarice:
  fixes fornication avarice :: "'a"
    and againstOwnBody carnal :: "'a \<Rightarrow> bool"
  assumes "avarice \<noteq> fornication"
    "carnal avarice"
    "\<forall> a. againstOwnBody a \<longrightarrow> a = fornication"
  shows "\<not> (\<forall> a. carnal a \<longrightarrow> againstOwnBody a)"
  using assms by blast

lemma a_corporeal_possession_does_not_make_the_avaricious_persons_delight_a_pleasure_of_touch:
  fixes accumulation :: "'a"
    and corporealPossession mentalDelight delightOfTouch :: "'a \<Rightarrow> bool"
  assumes "corporealPossession accumulation \<and> mentalDelight accumulation"
    "\<not> delightOfTouch accumulation"
  shows "(corporealPossession accumulation \<and> mentalDelight accumulation) \<and> \<not> (\<forall> a. corporealPossession a \<longrightarrow> delightOfTouch a)"
  using assms by blast

datatype gregorian_principal_vice = GregorianVainglory | GregorianEnvy | GregorianAnger | GregorianSadness | GregorianAvarice | GregorianGluttony | GregorianLust

fun completed_in_bodily_pleasure :: "gregorian_principal_vice \<Rightarrow> bool" where
  "completed_in_bodily_pleasure GregorianGluttony = True"
| "completed_in_bodily_pleasure GregorianLust = True"
| "completed_in_bodily_pleasure GregorianVainglory = False"
| "completed_in_bodily_pleasure GregorianEnvy = False"
| "completed_in_bodily_pleasure GregorianAnger = False"
| "completed_in_bodily_pleasure GregorianSadness = False"
| "completed_in_bodily_pleasure GregorianAvarice = False"

lemma gregorys_two_carnal_and_five_spiritual_principal_vices_form_an_exhaustive_partition_of_his_seven_named_kinds:
  fixes v :: gregorian_principal_vice
  shows "(completed_in_bodily_pleasure v \<longleftrightarrow> v = GregorianGluttony \<or> v = GregorianLust) \<and> (\<not> completed_in_bodily_pleasure v \<longleftrightarrow> v = GregorianVainglory \<or> v = GregorianEnvy \<or> v = GregorianAnger \<or> v = GregorianSadness \<or> v = GregorianAvarice)"
  by (cases v; simp)

lemma praise_and_food_can_both_be_apprehended_while_only_the_latter_case_is_completed_in_bodily_delight:
  fixes gluttony praise :: "'a"
    and food bodily carnal apprehended :: "'a \<Rightarrow> bool"
  assumes "food gluttony \<and> apprehended gluttony"
    "\<forall> a. food a \<longrightarrow> bodily a"
    "\<forall> a. bodily a \<longrightarrow> carnal a"
    "apprehended praise \<and> \<not> bodily praise"
  shows "(apprehended gluttony \<and> carnal gluttony) \<and> \<not> (\<forall> a. apprehended a \<longrightarrow> bodily a)"
proof -
  have food: "food gluttony" using assms(1) by blast
  note c = bodily_delight_classifies_gluttony[where foodDelight=food and bodilyCompletion=bodily and carnal=carnal and gluttony=gluttony, OF food assms(2,3)]
  from c assms(1,4) show ?thesis by blast
qed

end
