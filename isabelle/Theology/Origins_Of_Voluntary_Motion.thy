theory Origins_Of_Voluntary_Motion
  imports Action_For_An_End Moral_Voluntary
begin

lemma external_priority_in_one_order_leaves_an_internal_first_in_another:
  fixes appetitive presentation :: "'order"
    and object appetite :: "'source"
    and prior :: "'order \<Rightarrow> 'source \<Rightarrow> 'source \<Rightarrow> bool"
  assumes firstWithin: "(\<forall> s. \<not> prior appetitive s appetite)"
    and presentationFirst: "prior presentation object appetite"
  shows "(\<not> (\<forall> k s. \<not> prior k s appetite)) \<and> appetitive \<noteq> presentation"
proof
  show "\<not> (\<forall>k s. \<not> prior k s appetite)" using presentationFirst by blast
  show "appetitive \<noteq> presentation" using firstWithin presentationFirst by auto
qed

lemma presentation_and_bodily_change_can_precede_appetitive_motion_by_distinct_routes:
  fixes approach heat sense organ appetite :: "'stage"
    and leads :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes visible: "leads approach sense"
    and perception: "leads sense appetite"
    and temperature: "leads heat organ"
    and alteration: "leads organ appetite"
    and distinct: "sense \<noteq> organ"
  shows "((\<exists> x y. x \<noteq> y \<and> leads approach x \<and> leads x appetite \<and> leads heat y \<and> leads y appetite))"
using assms by blast

lemma first_causation_and_known_internal_motion_have_a_common_instance:
  fixes a :: "'act"
    and human internal movedByGod :: "'act \<Rightarrow> bool"
    and aims knows :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
  assumes instanceA: "human a"
    and dependence: "(\<forall> x. human x \<longrightarrow> movedByGod x)"
    and origin: "(\<forall> x. human x \<longrightarrow> internal x)"
    and endGiven: "(\<forall> x. human x \<longrightarrow> (\<exists> g. aims x g))"
    and apprehended: "(\<forall> x g. aims x g \<longrightarrow> knows x g)"
  shows "((\<exists> x. movedByGod x \<and> internal x \<and> (\<exists> g. aims x g \<and> knows x g))) \<and> \<not> ((\<forall> x. movedByGod x \<longrightarrow> \<not> internal x))"
proof -
  have local: "internal a \<and> (\<exists>g. aims a g \<and> knows a g)"
    by (rule known_end_and_internal_origin[OF origin endGiven apprehended instanceA])
  from local dependence instanceA show ?thesis by blast
qed

lemma rational_operation_supplies_a_witness_to_voluntary_action:
  fixes a :: "'act"
    and human rational voluntary :: "'act \<Rightarrow> bool"
  assumes act: "human a"
    and proper: "(\<forall> x. human x \<longrightarrow> rational x)"
    and damascene: "(\<forall> x. rational x \<longrightarrow> voluntary x)"
  shows "(\<exists> x. human x \<and> voluntary x)"
using assms by blast

lemma direction_to_an_end_and_internal_motion_can_belong_to_a_subject_unaware_of_the_end:
  fixes director subject :: "'mover"
    and endOfMotion :: "'good"
    and orders :: "'mover \<Rightarrow> 'mover \<Rightarrow> 'good \<Rightarrow> bool"
    and aims knows :: "'mover \<Rightarrow> 'good \<Rightarrow> bool"
    and internal :: "'mover \<Rightarrow> bool"
  assumes command: "orders director subject endOfMotion"
    and execution: "(\<forall> a b g. orders a b g \<longrightarrow> aims b g)"
    and unaware: "\<not> knows subject endOfMotion"
    and natural: "internal subject"
  shows "internal subject \<and> aims subject endOfMotion \<and> \<not> knows subject endOfMotion \<and> \<not> ((\<forall> a g. aims a g \<longrightarrow> knows a g))"
proof -
  have distinction: "aims subject endOfMotion \<and> \<not> (\<forall>a g. aims a g \<longrightarrow> knows a g)"
    by (rule receiving_direction_to_an_end_can_leave_the_directors_end_unknown[where orders=orders and director=director and g=endOfMotion]; use command execution unaware in blast)
  then show ?thesis using natural unaware by blast
qed

lemma a_sensed_particular_can_move_an_animal_without_rational_will:
  fixes animal :: "'agent"
    and g :: "'good"
    and apprehends seeks :: "'agent \<Rightarrow> 'good \<Rightarrow> bool"
    and universal hasWill internal :: "'agent \<Rightarrow> bool"
  assumes senses: "apprehends animal g"
    and pursues: "seeks animal g"
    and particular: "\<not> universal animal"
    and scope: "(\<forall> a. hasWill a \<longrightarrow> universal a)"
    and origin: "internal animal"
  shows "(internal animal \<and> (\<exists> x. apprehends animal x \<and> seeks animal x)) \<and> \<not> hasWill animal"
proof -
  have division: "(\<exists>x. apprehends animal x \<and> seeks animal x) \<and> \<not> hasWill animal"
    by (rule apprehending_a_particular_good_suffices_for_sense_without_giving_rational_will[where g=g]; use senses pursues particular scope in blast)
  then show ?thesis using origin by blast
qed

lemma the_mastery_of_opposed_courses_requires_deliberation:
  fixes agent :: "'agent"
    and senses moves deliberates master :: "'agent \<Rightarrow> bool"
  assumes perceived: "senses agent"
    and prompt: "(\<forall> a. senses a \<longrightarrow> moves a)"
    and mastery: "(\<forall> a. master a \<longrightarrow> deliberates a)"
    and instinctive: "\<not> deliberates agent"
  shows "moves agent \<and> \<not> master agent \<and> \<not> ((\<forall> a. moves a \<longrightarrow> master a))"
using assms by blast

lemma apprehension_of_an_end_does_not_yet_supply_a_judgment_of_proportion:
  fixes agent :: "'agent"
    and food step :: "'object"
    and apprehends understandsAsEnd :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
    and compares :: "'agent \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes senses: "apprehends agent food"
    and uncompared: "\<not> compares agent step food"
  shows "apprehends agent food \<and> \<not> (apprehends agent food \<and> understandsAsEnd agent food \<and> compares agent step food)"
using assms by blast

lemma participation_in_the_voluntary_does_not_alone_ground_praise_or_blame:
  fixes animal child :: "'agent"
    and participates perfect praise blame :: "'agent \<Rightarrow> bool"
  assumes aristotleAnimal: "participates animal"
    and aristotleChild: "participates child"
    and imperfect: "\<not> perfect animal"
    and praiseRule: "(\<forall> a. praise a \<longrightarrow> perfect a)"
    and blameRule: "(\<forall> a. blame a \<longrightarrow> perfect a)"
  shows "participates child \<and> participates animal \<and> \<not> (praise animal \<or> blame animal)"
using assms by blast

lemma the_objection_from_novel_motion_requires_an_exclusion_between_two_kinds_of_origin:
  fixes human novel preceded internal voluntary :: "'act \<Rightarrow> bool"
  assumes temporal: "(\<forall> a. human a \<longrightarrow> novel a)"
    and physical: "(\<forall> a. novel a \<longrightarrow> preceded a)"
    and exclusivity: "(\<forall> a. preceded a \<longrightarrow> \<not> internal a)"
    and definitionV: "(\<forall> a. voluntary a \<longrightarrow> internal a)"
  shows "(\<forall> a. human a \<longrightarrow> \<not> voluntary a)"
using assms by blast

lemma the_objection_from_rational_will_requires_univocal_denominative_predication:
  fixes animal :: "'agent"
    and rational will voluntary :: "'agent \<Rightarrow> bool"
  assumes brute: "\<not> rational animal"
    and faculty: "(\<forall> a. will a \<longrightarrow> rational a)"
    and univocal: "(\<forall> a. voluntary a \<longrightarrow> will a)"
  shows "\<not> will animal \<and> \<not> voluntary animal"
using assms by blast

end
