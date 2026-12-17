theory The_Object_And_The_Changing_Organ
  imports Moral_Passivity Aquinas_VitalPowers
begin

lemma priority_in_apprehending_is_consistent_with_a_greater_degree_of_passivity_in_appetite:
  fixes knowing desiring :: "'power"
    and prior :: "'power \<Rightarrow> 'power \<Rightarrow> bool"
    and distance passivity :: "'power \<Rightarrow> nat"
  assumes precedes: "prior knowing desiring"
    and further: "distance knowing < distance desiring"
    and defectiveOrder: "(\<forall> x y. distance x < distance y \<longrightarrow> passivity x < passivity y)"
  shows "passivity knowing < passivity desiring \<and> \<not> ((\<forall> x y. prior x y \<longrightarrow> passivity y \<le> passivity x))"
proof -
  have lt: "passivity knowing < passivity desiring" using defectiveOrder further by blast
  have notLe: "\<not> passivity desiring \<le> passivity knowing" using lt by simp
  show ?thesis using lt notLe precedes by blast
qed

lemma the_appetitive_power_can_initiate_external_action_precisely_because_it_is_drawn_to_an_object:
  fixes appetite knowledge :: "'power"
    and thing :: "'good"
    and approaches holdsLikeness pursuesExternally :: "'power \<Rightarrow> 'good \<Rightarrow> bool"
    and showsPassivity :: "'power \<Rightarrow> bool"
  assumes desire: "approaches appetite thing"
    and cognition: "holdsLikeness knowledge thing"
    and attraction: "(\<forall> f g. approaches f g \<longrightarrow> showsPassivity f)"
    and execution: "(\<forall> f g. approaches f g \<longrightarrow> pursuesExternally f g)"
  shows "(showsPassivity appetite \<and> pursuesExternally appetite thing) \<and> holdsLikeness knowledge thing \<and> \<not> ((\<forall> f g. pursuesExternally f g \<longrightarrow> \<not> showsPassivity f))"
proof -
  have both: "showsPassivity appetite \<and> holdsLikeness knowledge thing"
    by (rule appetite_is_drawn_to_the_thing_itself[where approaches=approaches and appetite=appetite and thing=thing and holdsLikeness=holdsLikeness and knowledge=knowledge and showsPassivity=showsPassivity, OF desire cognition attraction])
  show ?thesis using both execution desire by blast
qed

lemma a_common_bodily_organ_does_not_make_every_natural_alteration_an_act_of_sense:
  fixes eye stone :: "'bearer"
    and colored receivesColor warmed receivesHeat sensesHeat :: "'bearer \<Rightarrow> bool"
  assumes sight: "receivesColor eye"
    and noPigment: "\<not> colored eye"
    and heat: "warmed stone"
    and inanimate: "\<not> receivesHeat stone"
    and perception: "(\<forall> x. sensesHeat x \<longrightarrow> receivesHeat x)"
  shows "((\<exists> x. receivesColor x \<and> \<not> colored x)) \<and> ((\<exists> x. warmed x \<and> \<not> sensesHeat x)) \<and> \<not> ((\<forall> x. warmed x \<longrightarrow> sensesHeat x))"
proof -
  have stoneCase: "warmed stone \<and> \<not> sensesHeat stone"
    by (rule incidental_heating_does_not_amount_to_sensing_heat[where stone=stone and warmed=warmed and receivesIntentionally=receivesHeat and sensesHeat=sensesHeat, OF heat inanimate perception])
  show ?thesis using stoneCase sight noPigment by blast
qed

lemma fatigue_from_intense_vision_and_the_organic_change_in_anger_have_different_roles:
  fixes ordinary intense angry :: "'episode"
    and sees angers altered :: "'episode \<Rightarrow> bool"
  assumes usual: "sees ordinary \<and> \<not> altered ordinary"
    and strain: "sees intense \<and> altered intense"
    and anger: "angers angry"
    and materialAccount: "(\<forall> a. angers a \<longrightarrow> altered a)"
  shows "((\<exists> a. sees a \<and> altered a)) \<and> \<not> ((\<forall> a. sees a \<longrightarrow> altered a)) \<and> altered angry \<and> ((\<forall> a. angers a \<longrightarrow> altered a))"
using assms by blast

lemma several_latin_names_for_the_same_movements_support_the_attribution_of_passions_to_appetite:
  fixes episode :: "'movement"
    and disturbance affection passion :: "'name"
    and names :: "'name \<Rightarrow> 'movement \<Rightarrow> bool"
    and appetitive :: "'movement \<Rightarrow> bool"
  assumes ciceronian: "names disturbance episode"
    and affective: "names affection episode"
    and sameMovements: "(\<forall> m. names passion m \<longleftrightarrow> names affection m)"
    and faculty: "(\<forall> m. names affection m \<longrightarrow> appetitive m)"
  shows "(names disturbance episode \<and> names affection episode \<and> names passion episode) \<and> ((\<forall> m. names passion m \<longrightarrow> appetitive m))"
using assms by blast

end
