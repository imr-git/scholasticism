theory Aquinas_PersonalPredication
  imports Aquinas_PersonalNames
begin

lemma one_essence_with_real_relational_distinction:
  fixes a b :: "'e"
    and divineEssence :: "'f"
    and realityOf :: "'e \<Rightarrow> 'f"
    and opposed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "realityOf a = divineEssence"
      "realityOf b = divineEssence"
      "opposed a b"
      "(\<forall> p. \<not> opposed p p)"
  shows "realityOf a = realityOf b \<and> a \<noteq> b"
  using assms by metis

lemma three_persons_of_one_essence:
  fixes father son spirit :: "'e"
    and divineEssence :: "'f"
    and nature :: "'e \<Rightarrow> 'f"
    and person :: "'e \<Rightarrow> bool"
  assumes "person father \<and> person son \<and> person spirit"
      "(\<forall> p. person p \<longrightarrow> nature p = divineEssence)"
  shows "nature father = nature son \<and> nature son = nature spirit"
  using assms by metis

lemma substantive_and_adjectival_number:
  fixes a b :: "'e"
    and formOf :: "'e \<Rightarrow> 'f"
    and eternal :: "'f \<Rightarrow> bool"
  assumes "formOf a = formOf b"
      "a \<noteq> b"
      "eternal (formOf a)"
  shows "formOf a = formOf b \<and> a \<noteq> b \<and> eternal (formOf a) \<and> eternal (formOf b)"
  using assms by simp

lemma the_concrete_name_supposes_for_a_person:
  fixes father :: "'e"
    and divine begets :: "'e \<Rightarrow> bool"
  assumes "divine father"
      "begets father"
      "(\<forall> p. begets p \<longrightarrow> p = father)"
  shows "(\<forall> p. (divine p \<and> begets p) \<longleftrightarrow> p = father)"
  using assms by blast

lemma begetting_is_not_a_relation_of_the_essence_to_itself:
  fixes father son :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and purportedGeneration :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "nature father = nature son"
      "(\<forall> n. \<not> purportedGeneration n n)"
  shows "\<not> purportedGeneration (nature father) (nature son)"
  using assms by metis

lemma substantive_names_of_the_persons_reach_one_essence:
  fixes divineEssence :: "'f"
    and father son spirit :: "'e"
    and realityOf :: "'e \<Rightarrow> 'f"
    and nameApplies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> p. realityOf p = divineEssence)"
      "(\<forall> p. nameApplies p (realityOf p))"
  shows "nameApplies father divineEssence \<and> nameApplies son divineEssence \<and> nameApplies spirit divineEssence"
  using assms by metis

lemma appropriation_without_an_exclusive_attribute:
  fixes son father :: "'e"
    and wisdom :: "'f"
    and resembles :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and appropriated :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and possesses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "resembles wisdom son"
      "(\<forall> f p. resembles f p \<longrightarrow> appropriated f p)"
      "possesses father wisdom \<and> possesses son wisdom"
  shows "appropriated wisdom son \<and> possesses father wisdom \<and> possesses son wisdom"
  using assms by blast

lemma eternity_fits_the_father_under_a_specific_aspect:
  fixes father :: "'e"
    and eternity :: "'f"
    and noBeginning :: "'g"
    and signifies :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and characterizes :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and appropriate :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies eternity noBeginning"
      "characterizes father noBeginning"
      "(\<forall> f p a. signifies f a \<longrightarrow> characterizes p a \<longrightarrow> appropriate f p)"
  shows "appropriate eternity father"
  using assms by blast

lemma a_personal_property_can_be_the_person_and_be_in_the_person:
  fixes p :: "'e"
    and properForm essence personReality :: "'f"
    and formOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and inPerson :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "properForm = essence"
      "personReality = essence"
      "formOf properForm p"
      "(\<forall> f x. formOf f x \<longrightarrow> inPerson f x)"
  shows "properForm = personReality \<and> inPerson properForm p"
  using assms by metis

lemma intrinsic_relations_distinguish_the_hypostases:
  fixes father son :: "'e"
    and paternal filial :: "'f"
    and constitutedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and opposed :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "constitutedBy father paternal"
      "constitutedBy son filial"
      "opposed paternal filial"
      "(\<forall> p a b. constitutedBy p a \<longrightarrow> constitutedBy p b \<longrightarrow> \<not> opposed a b)"
  shows "father \<noteq> son"
  using assms by blast

lemma removing_the_constitutive_property_removes_the_personal_account:
  fixes graspsFather graspsPaternity knowsNature :: "'e \<Rightarrow> bool"
  assumes "(\<forall> k. graspsFather k \<longrightarrow> graspsPaternity k)"
      "(\<exists> k. knowsNature k \<and> \<not> graspsPaternity k)"
  shows "(\<exists> k. knowsNature k \<and> \<not> graspsFather k)"
  using assms by blast

lemma two_explanatory_orders_of_a_notional_act:
  fixes person relationAsConstitutive relationAsRelative act :: "'e"
    and conceptuallyPrior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conceptuallyPrior relationAsConstitutive person"
      "conceptuallyPrior person act"
      "(\<forall> x y z. conceptuallyPrior x y \<longrightarrow> conceptuallyPrior y z \<longrightarrow> conceptuallyPrior x z)"
      "conceptuallyPrior act relationAsRelative"
  shows "conceptuallyPrior relationAsConstitutive act \<and> conceptuallyPrior act relationAsRelative"
  using assms by blast

lemma acts_designate_the_order_of_origin:
  fixes relationOfOrigin :: "'e \<Rightarrow> bool"
    and designates :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and notional :: "'f \<Rightarrow> bool"
  assumes "(\<exists> r. relationOfOrigin r)"
      "(\<forall> r. relationOfOrigin r \<longrightarrow> (\<exists> a. designates a r))"
      "(\<forall> a r. designates a r \<longrightarrow> relationOfOrigin r \<longrightarrow> notional a)"
  shows "(\<exists> a r. notional a \<and> designates a r)"
  using assms by blast

lemma concomitant_willing_and_generation_by_nature:
  fixes filial :: "'e"
    and willed determinedByChoice necessarilyLike :: "'e \<Rightarrow> bool"
  assumes "willed filial"
      "necessarilyLike filial"
      "(\<forall> x. determinedByChoice x \<longrightarrow> \<not> necessarilyLike x)"
  shows "willed filial \<and> \<not> determinedByChoice filial"
  using assms by blast

lemma the_entire_undivided_nature_is_communicated:
  fixes father son :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and communicatesPart communicatesWhole :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and divisible :: "'f \<Rightarrow> bool"
  assumes "communicatesPart father son \<or> communicatesWhole father son"
      "(\<forall> x y. communicatesPart x y \<longrightarrow> divisible (nature x))"
      "\<not> divisible (nature father)"
  shows "communicatesWhole father son"
  using assms by blast

lemma powers_correspond_to_generation_and_spiration:
  fixes father son :: "'e"
    and generation spiration :: "'f"
    and sourceOf powerFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sourceOf father generation"
      "sourceOf father spiration \<and> sourceOf son spiration"
      "(\<forall> a f. sourceOf a f \<longrightarrow> powerFor a f)"
  shows "powerFor father generation \<and> powerFor father spiration \<and> powerFor son spiration"
  using assms by blast

lemma nature_as_the_principle_by_which_generation_occurs:
  fixes father son :: "'e"
    and nature paternity :: "'f"
    and resemblesIn actsThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "actsThrough father nature \<or> actsThrough father paternity"
      "(\<forall> f. actsThrough father f \<longrightarrow> resemblesIn son f)"
      "\<not> resemblesIn son paternity"
  shows "actsThrough father nature"
  using assms by blast

lemma one_word_and_one_love_exclude_further_personal_termini:
  fixes son spirit :: "'e"
    and personalTerm intellectual loving :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. personalTerm x \<longrightarrow> intellectual x \<or> loving x)"
      "(\<forall> x. intellectual x \<longrightarrow> x = son)"
      "(\<forall> x. loving x \<longrightarrow> x = spirit)"
  shows "(\<forall> x. x \<noteq> son \<longrightarrow> x \<noteq> spirit \<longrightarrow> \<not> personalTerm x)"
  using assms by blast

end
