theory One_Intention_And_Several_Goods
  imports Lombard_Ends_And_Elicited_Acts_Arguments Moral_Intention Willing_The_Good_And_Its_Means Enjoyment_And_Its_End
begin

lemma one_treatment_can_intend_the_preparation_and_the_health_without_two_last_ends:
  fixes treatment :: "'act"
    and preparation health :: "'end"
    and intends :: "'act \<Rightarrow> 'end \<Rightarrow> bool"
    and through :: "'act \<Rightarrow> 'end \<Rightarrow> 'end \<Rightarrow> bool"
    and ultimate :: "'end \<Rightarrow> bool"
  assumes order: "through treatment preparation health"
    and near: "(\<forall> a x y. through a x y \<longrightarrow> intends a x)"
    and far: "(\<forall> a x y. through a x y \<longrightarrow> intends a y)"
    and distinct: "preparation \<noteq> health"
    and oneLast: "(\<forall> x y. ultimate x \<longrightarrow> ultimate y \<longrightarrow> x = y)"
  shows "((\<exists> x y. x \<noteq> y \<and> intends treatment x \<and> intends treatment y)) \<and> \<not> (ultimate preparation \<and> ultimate health)"
proof -
  have b: "\<exists>x y. x \<noteq> y \<and> intends treatment x \<and> intends treatment y" by (rule simultaneous_intentions[where aimsThrough=through and preparation=preparation and health=health, OF order near far distinct])
  with distinct oneLast show ?thesis by blast
qed

lemma subordinating_food_to_preaching_realizes_the_distinction_in_augustines_prohibition:
  fixes eating preaching kingdom :: "'end"
    and forSake :: "'end \<Rightarrow> 'end \<Rightarrow> bool"
    and ultimate :: "'end \<Rightarrow> bool"
  assumes food: "forSake eating preaching"
    and mission: "forSake preaching kingdom"
    and distinct: "preaching \<noteq> kingdom"
    and further: "eating \<noteq> kingdom"
    and chain: "(\<forall> x y z. forSake x y \<longrightarrow> forSake y z \<longrightarrow> forSake x z)"
    and limit: "(\<forall> x y. ultimate x \<longrightarrow> forSake x y \<longrightarrow> x = y)"
  shows "forSake eating kingdom \<and> \<not> ultimate eating \<and> \<not> ultimate preaching"
proof -
  have h: "forSake eating kingdom \<and> \<not> ultimate preaching" by (rule eating_for_preaching_is_compatible_with_a_single_ultimate_end[where eating=eating and preaching=preaching and kingdom=kingdom, OF food mission distinct chain limit])
  with further limit show ?thesis by blast
qed

lemma one_instrument_can_be_selected_on_account_of_two_independent_benefits:
  fixes tongue alternative :: "'instrument"
    and taste speech :: "'benefit"
    and serves :: "'instrument \<Rightarrow> 'benefit \<Rightarrow> bool"
    and ordered :: "'benefit \<Rightarrow> 'benefit \<Rightarrow> bool"
    and comparable preferred :: "'instrument \<Rightarrow> 'instrument \<Rightarrow> bool"
  assumes bothUses: "serves tongue taste \<and> serves tongue speech"
    and oneUse: "serves alternative taste \<and> \<not> serves alternative speech"
    and independent: "\<not> ordered taste speech \<and> \<not> ordered speech taste"
    and otherwiseEqual: "comparable tongue alternative"
    and moreUseful: "(\<forall> x y. comparable x y \<longrightarrow> serves x taste \<longrightarrow> serves x speech \<longrightarrow> serves y taste \<longrightarrow> \<not> serves y speech \<longrightarrow> preferred x y)"
  shows "preferred tongue alternative \<and> taste \<noteq> speech \<and> \<not> ((\<forall> x a b. serves x a \<longrightarrow> serves x b \<longrightarrow> (ordered a b \<or> ordered b a)))"
using assms by blast

lemma separate_goods_can_be_intended_as_one_under_a_common_description:
  fixes wine clothing :: "'good"
    and gain :: "'aspect"
    and under :: "'good \<Rightarrow> 'aspect"
    and chosen :: "'good \<Rightarrow> bool"
    and considered :: "'aspect \<Rightarrow> bool"
  assumes first: "under wine = gain"
    and second: "under clothing = gain"
    and different: "wine \<noteq> clothing"
    and goods: "chosen wine \<and> chosen clothing"
    and oneAccount: "(\<forall> x. chosen x \<longrightarrow> considered (under x))"
  shows "((\<exists> a b. a \<noteq> b \<and> chosen a \<and> chosen b \<and> under a = under b)) \<and> considered gain \<and> \<not> ((\<forall> a b. under a = under b \<longrightarrow> a = b))"
using assms by metis

lemma the_constituents_of_a_balanced_state_can_share_one_end_without_becoming_identical:
  fixes balanced deficient :: "'condition"
    and heat cold :: "'factor"
    and due :: "'condition \<Rightarrow> 'factor \<Rightarrow> bool"
    and rightBalance :: "'condition \<Rightarrow> bool"
  assumes joint: "(\<forall> c. rightBalance c \<longleftrightarrow> due c heat \<and> due c cold)"
    and proportioned: "due balanced heat \<and> due balanced cold"
    and uneven: "due deficient heat \<and> \<not> due deficient cold"
  shows "rightBalance balanced \<and> \<not> rightBalance deficient \<and> heat \<noteq> cold \<and> \<not> ((\<forall> c. due c heat \<longrightarrow> rightBalance c))"
using assms by blast

lemma seeing_a_window_as_an_object_and_using_it_to_see_a_passerby_count_acts_under_different_descriptions:
  fixes bareWindow barePasser throughWindow :: "'act"
    and window passer :: "'object"
    and focus :: "'act \<Rightarrow> 'object"
    and bearsOn :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and willingFor :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes one: "focus bareWindow = window"
    and two: "focus barePasser = passer"
    and different: "window \<noteq> passer"
    and instrumental: "willingFor throughWindow window passer"
    and material: "(\<forall> a x y. willingFor a x y \<longrightarrow> bearsOn a x)"
    and reason: "(\<forall> a x y. willingFor a x y \<longrightarrow> bearsOn a y)"
  shows "bareWindow \<noteq> barePasser \<and> ((\<exists> a. bearsOn a window \<and> bearsOn a passer)) \<and> \<not> ((\<forall> a x y. bearsOn a x \<longrightarrow> bearsOn a y \<longrightarrow> x = y))"
proof -
  have b: "\<exists>a. bearsOn a window \<and> bearsOn a passer" by (rule one_movement_toward_means_under_end[where willing=throughWindow and willingFor=willingFor and medicine=window and health=passer, OF instrumental material reason])
  with different one two show ?thesis by metis
qed

lemma the_end_can_be_intended_before_any_particular_means_is_selected:
  fixes before after :: "'act"
    and medicine :: "'means"
    and health :: "'end"
    and intends :: "'act \<Rightarrow> 'end \<Rightarrow> bool"
    and chooses :: "'act \<Rightarrow> 'means \<Rightarrow> bool"
  assumes aim: "intends before health"
    and unsettled: "\<not> ((\<exists> m. chooses before m))"
    and choice: "chooses after medicine"
    and forHealth: "intends after health"
  shows "(intends after health \<and> chooses after medicine) \<and> before \<noteq> after \<and> \<not> ((\<forall> a. intends a health \<longrightarrow> ((\<exists> m. chooses a m))))"
using assms by blast

lemma aiming_by_instinct_and_ordering_ones_own_means_are_unequal_conditions:
  fixes animal :: "'agent"
    and beast instinct directed principalAim orders rational seeksFood :: "'agent \<Rightarrow> bool"
  assumes brute: "beast animal"
    and natural: "(\<forall> a. beast a \<longrightarrow> instinct a)"
    and motion: "(\<forall> a. instinct a \<longrightarrow> directed a)"
    and ruler: "(\<forall> a. principalAim a \<longrightarrow> orders a)"
    and deliberation: "(\<forall> a. orders a \<longrightarrow> rational a)"
    and limit: "(\<forall> a. beast a \<longrightarrow> \<not> rational a)"
    and appetite: "seeksFood animal"
  shows "(seeksFood animal \<and> directed animal \<and> \<not> principalAim animal) \<and> \<not> ((\<forall> a. seeksFood a \<longrightarrow> principalAim a))"
proof -
  have h: "directed animal \<and> \<not> principalAim animal" by (rule animal_intends_as_moved[where beast=beast and b=animal and byInstinct=instinct and orders=orders and rational=rational, OF brute natural motion ruler deliberation limit])
  with appetite show ?thesis by blast
qed

lemma enjoyment_in_the_attained_food_does_not_require_the_prior_comparison_of_means:
  fixes person animal :: "'agent"
    and perceives understands free rests enjoys perfected principalAim :: "'agent \<Rightarrow> bool"
  assumes broad: "(\<forall> a. enjoys a \<longleftrightarrow> perceives a \<and> rests a)"
    and full: "(\<forall> a. perfected a \<longleftrightarrow> enjoys a \<and> understands a \<and> free a)"
    and human: "perceives person \<and> rests person \<and> understands person \<and> free person"
    and sensitive: "perceives animal \<and> rests animal"
    and instinct: "\<not> understands animal"
    and principal: "(\<forall> a. principalAim a \<longrightarrow> understands a)"
  shows "(perfected person \<and> enjoys animal \<and> \<not> perfected animal) \<and> \<not> principalAim animal \<and> \<not> ((\<forall> a. enjoys a \<longrightarrow> principalAim a))"
proof -
  have previous: "perfected person \<and> enjoys animal \<and> \<not> perfected animal \<and> \<not> (\<forall>x. enjoys x \<longrightarrow> perfected x)"
    by (rule perfect_and_imperfect_enjoyment_reconcile_the_two_augustinian_witnesses[where human=person and beast=animal and particular=perceives and universal=understands and delight=rests, OF broad full human sensitive instinct])
  with instinct principal show ?thesis by blast
qed

lemma one_assent_in_a_demonstration_can_include_its_reason_without_collapsing_the_two_objects:
  fixes prior proofAct :: "'act"
    and principle conclusion :: "'object"
    and grasps :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and because :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes known: "grasps prior principle"
    and openCase: "\<not> grasps prior conclusion"
    and inference: "because proofAct conclusion principle"
    and assent: "(\<forall> a x y. because a x y \<longrightarrow> grasps a x \<and> grasps a y)"
  shows "(principle \<noteq> conclusion \<and> prior \<noteq> proofAct) \<and> ((\<exists> a. grasps a principle \<and> grasps a conclusion)) \<and> \<not> ((\<forall> a. grasps a principle \<longrightarrow> grasps a conclusion))"
proof -
  have h: "principle \<noteq> conclusion \<and> prior \<noteq> proofAct \<and> grasps proofAct principle \<and> grasps proofAct conclusion \<and> \<not> (\<forall>a. grasps a principle \<longrightarrow> grasps a conclusion)"
    by (rule an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone[where simple=prior and demonstrative=proofAct and principle=principle and conclusion=conclusion, OF known openCase inference assent])
  then show ?thesis by blast
qed

end
