theory Capacity_And_Degrees_Of_Happiness
  imports Moral_Acquisition Aquinas_ReflectiveKnowledge Aquinas_AngelicKnowledge Aquinas_Vision
begin

lemma one_universal_can_be_reached_by_inquiry_and_by_immediate_insight:
  fixes truth :: "'t" and universal sensed follows seenInPrinciple needsInquiry :: "'t \<Rightarrow> bool"
    and humanAt :: "nat \<Rightarrow> 't \<Rightarrow> bool"
  assumes u: "universal truth" and limit: "\<And>t. universal t \<Longrightarrow> \<not> sensed t"
    and d: "follows truth" and angel: "\<forall>t. follows t \<longrightarrow> seenInPrinciple t"
    and direct: "\<forall>t. seenInPrinciple t \<longrightarrow> \<not> needsInquiry t"
    and initial: "\<not> humanAt 0 truth" and reached: "\<exists>n. humanAt n truth"
  shows "\<not> sensed truth \<and> seenInPrinciple truth \<and> \<not> needsInquiry truth \<and> (\<exists>n>0. humanAt n truth)"
proof -
  have insight: "\<not> needsInquiry truth"
    using principles_contain_conclusions_without_acquisition_by_discourse[OF angel direct] d by blast
  obtain n where knows: "humanAt n truth" using reached by blast
  have "n > 0" using initial knows by (cases n) auto
  then show ?thesis using insight angel d limit[OF u] knows by blast
qed

lemma a_separated_knower_refutes_a_permanent_requirement_for_bodily_images:
  fixes s :: "'s" and separated receives understands usesOrgan usesImage :: "'s \<Rightarrow> bool"
  assumes state: "separated s" and comm: "\<forall>x. separated x \<longrightarrow> receives x"
    and intellect: "\<forall>x. receives x \<longrightarrow> understands x" and apart: "\<forall>x. separated x \<longrightarrow> \<not> usesOrgan x"
    and body: "\<And>x. usesImage x \<Longrightarrow> usesOrgan x"
  shows "understands s \<and> \<not> usesImage s \<and> \<not> (\<forall>x. understands x \<longrightarrow> usesImage x)"
  using separation_allows_understanding_without_the_bodily_image[OF state comm intellect apart] body by blast

lemma an_intellect_can_reach_above_an_angel_without_acquiring_angelic_rank:
  fixes human angel god :: "'e" and rank :: "'e \<Rightarrow> nat" and knows attains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and fulfilled :: "'e \<Rightarrow> bool"
  assumes "rank human < rank angel" "rank angel < rank god" "knows human god"
    "\<And>x. attains x god \<Longrightarrow> fulfilled x"
  shows "(\<exists>g. knows human g \<and> rank angel < rank g) \<and> \<not> (rank angel < rank human) \<and>
    (attains human god \<longrightarrow> fulfilled human)" using assms by (meson less_asym)

lemma the_psalmist_supplies_a_human_witness_under_the_instruction_premise:
  fixes human taught blessed capable :: "'p \<Rightarrow> bool"
  assumes "\<exists>x. human x \<and> taught x" "\<And>x. human x \<Longrightarrow> taught x \<Longrightarrow> blessed x"
    "\<And>x. blessed x \<Longrightarrow> capable x"
  shows "(\<exists>x. human x \<and> blessed x \<and> capable x) \<and> \<not> (\<forall>x. human x \<longrightarrow> \<not> capable x)"
  using assms by blast

lemma intellectual_appetite_and_possible_vision_give_two_arguments_for_attainability:
  fixes p :: "'p" and g :: "'g" and grasps desires capacity :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and openTo sees happy :: "'p \<Rightarrow> 'w \<Rightarrow> bool"
  assumes thought: "grasps p g" and love: "desires p g"
    and reach: "\<forall>x a. grasps x a \<longrightarrow> desires x a \<longrightarrow> capacity x a"
    and fulfilment: "\<forall>x. capacity x g \<longrightarrow> (\<exists>w. openTo x w \<and> happy x w)"
    and vision: "\<exists>w. openTo p w \<and> sees p w" and endOfVision: "\<And>x w. sees x w \<Longrightarrow> happy x w"
  shows "(\<exists>w. openTo p w \<and> happy p w) \<and> (\<exists>w. openTo p w \<and> sees p w \<and> happy p w)"
proof -
  have first: "\<exists>w. openTo p w \<and> happy p w" using capacity_for_happiness
    [where canBeHappy="\<lambda>x. \<exists>w. openTo x w \<and> happy x w", OF thought love reach fulfilment] .
  from vision obtain w where w: "openTo p w" "sees p w" by blast
  show ?thesis by (intro conjI, rule first, rule exI[of _ w], use w endOfVision in blast)
qed

lemma an_equal_wage_and_distinct_dwellings_can_describe_the_same_two_recipients:
  fixes a b :: "'p" and wage :: "'p \<Rightarrow> 'g" and dwelling :: "'p \<Rightarrow> 'd" and merit degree :: "'p \<Rightarrow> nat"
    and coin :: "'g" and signified :: "'d \<Rightarrow> nat"
  assumes "\<And>x. wage x = coin" "signified (dwelling a) < signified (dwelling b)"
    "\<And>x. merit x = signified (dwelling x)" "\<And>x y. merit x < merit y \<Longrightarrow> degree x < degree y"
  shows "wage a = wage b \<and> dwelling a \<noteq> dwelling b \<and> degree a < degree b"
  using assms by auto

lemma better_disposition_can_raise_fruition_while_the_supreme_object_remains_equal:
  fixes a b :: "'p" and god :: "'g" and object :: "'p \<Rightarrow> 'g" and better enjoysMore happier :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and above :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes one: "\<forall>x. object x = god" and d: "better a b"
    and gift: "\<forall>x y. better x y \<longrightarrow> enjoysMore x y" and measure: "\<forall>x y. enjoysMore x y \<longrightarrow> happier x y"
    and supreme: "\<And>g. \<not> above g god"
  shows "object a = object b \<and> happier a b \<and> \<not> above (object a) (object b)"
  using one_object_unequal_fruition[OF one d gift measure] one supreme by auto

lemma satiety_of_each_desire_does_not_force_equality_of_participation:
  shows "\<exists>wants hasGood :: bool \<Rightarrow> unit \<Rightarrow> bool. \<exists>degree :: bool \<Rightarrow> nat.
    (\<forall>p. wants p ()) \<and> (\<forall>p g. wants p g \<longrightarrow> hasGood p g) \<and> degree False < degree True"
  by (rule exI[of _ "\<lambda>p g. True"], rule exI[of _ "\<lambda>p g. True"],
      rule exI[of _ "\<lambda>p. if p then 2 else 1"], simp)

lemma adding_knowledge_of_created_things_at_fixed_fruition_preserves_the_degree:
  fixes a b :: "'p" and divineFruition otherKnowledge degree :: "'p \<Rightarrow> nat"
  assumes "divineFruition a = divineFruition b" "otherKnowledge a < otherKnowledge b"
    "\<And>x y. divineFruition x = divineFruition y \<Longrightarrow> degree x = degree y"
  shows "degree a = degree b \<and> \<not> (\<forall>x y. otherKnowledge x < otherKnowledge y \<longrightarrow> degree x < degree y)"
proof -
  have equal: "degree a = degree b" by (rule assms(3)[OF assms(1)])
  have notAll: "\<not> (\<forall>x y. otherKnowledge x < otherKnowledge y \<longrightarrow> degree x < degree y)"
  proof
    assume rule: "\<forall>x y. otherKnowledge x < otherKnowledge y \<longrightarrow> degree x < degree y"
    have less: "degree a < degree b" using rule[rule_format, OF assms(2)] .
    from less equal show False by simp
  qed
  show ?thesis by (rule conjI[OF equal notAll])
qed

lemma the_first_parts_argument_for_vision_supplies_a_possible_human_fulfilment:
  fixes human wonders desiresCause :: "'p \<Rightarrow> bool" and possible sees fulfilled :: "'p \<Rightarrow> 'w \<Rightarrow> bool"
  assumes observer: "\<exists>p. human p \<and> wonders p" and inquiry: "\<forall>p. wonders p \<longrightarrow> desiresCause p"
    and attain: "\<forall>p. human p \<longrightarrow> desiresCause p \<longrightarrow> (\<exists>w. possible p w \<and> sees p w)"
    and endOfVision: "\<And>p w. sees p w \<Longrightarrow> fulfilled p w"
  shows "\<exists>p w. human p \<and> possible p w \<and> sees p w \<and> fulfilled p w"
  using desire_to_know_the_first_cause[where canAttain="\<lambda>p. \<exists>w. possible p w \<and> sees p w",
    OF observer inquiry attain] endOfVision by blast

end
