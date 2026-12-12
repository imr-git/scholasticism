theory The_Order_Of_Inquiry_About_Angels
  imports Aquinas_AngelicKnowledge Aquinas_AngelicEnd Moral_Love_Effects
begin

lemma knowing_a_revealed_mystery_does_not_set_the_range_of_natural_angelic_knowledge:
  fixes angel :: "'subject"
    and first other :: "'mystery"
    and natural given graced :: "'subject \<Rightarrow> 'mystery \<Rightarrow> bool"
  assumes hidden: "\<not> natural angel first"
    and manifest: "given angel first"
    and reception: "(\<forall> a x. given a x \<longrightarrow> graced a x)"
    and condition: "(\<forall> a x. graced a x \<longrightarrow> given a x)"
    and undisclosed: "\<not> given angel other"
  shows "(graced angel first \<and> \<not> natural angel first) \<and> \<not> graced angel other \<and> first \<noteq> other"
proof -
  have pair: "graced angel first \<and> \<not> natural angel first" by (rule graced_disclosure_of_hidden_mysteries[where angel=angel and mystery=first and naturallyKnown=natural and disclosed=given and knownByGrace=graced, OF hidden manifest reception])
  with condition undisclosed manifest show ?thesis by metis
qed

lemma several_elective_acts_can_derive_from_love_of_the_same_end:
  fixes agent :: "'subject"
    and first second :: "'act"
    and endGood :: "'good"
    and acts :: "'subject \<Rightarrow> 'act \<Rightarrow> bool"
    and forEnd :: "'subject \<Rightarrow> 'act \<Rightarrow> 'good \<Rightarrow> bool"
    and loved :: "'subject \<Rightarrow> 'good \<Rightarrow> bool"
  assumes one: "acts agent first"
    and two: "acts agent second"
    and distinct: "first \<noteq> second"
    and finality: "(\<forall> a b. acts a b \<longrightarrow> (\<exists> g. forEnd a b g))"
    and affection: "(\<forall> a b g. forEnd a b g \<longrightarrow> loved a g)"
    and common: "(\<forall> act g. forEnd agent act g \<longrightarrow> g = endGood)"
  shows "(forEnd agent first endGood \<and> forEnd agent second endGood \<and> loved agent endGood) \<and> \<not> ((\<forall> x y. forEnd agent x endGood \<longrightarrow> forEnd agent y endGood \<longrightarrow> x = y))"
proof -
  have aa: "\<exists> g. forEnd agent first g \<and> loved agent g" by (rule all_agency_has_a_loved_end[where acts=acts and forEnd=forEnd and loved=loved and p=agent and a=first, OF one finality affection])
  have bb: "\<exists> g. forEnd agent second g \<and> loved agent g" by (rule all_agency_has_a_loved_end[where acts=acts and forEnd=forEnd and loved=loved and p=agent and a=second, OF two finality affection])
  from aa bb common distinct show ?thesis by metis
qed

lemma loss_of_charity_and_limited_disclosure_leave_a_fallen_angels_natural_knowledge_intact:
  fixes subject :: "'subject"
    and admitted withheld :: "'mystery"
    and fallen capacity science charity affective :: "'subject \<Rightarrow> bool"
    and disclosed speculative :: "'subject \<Rightarrow> 'mystery \<Rightarrow> bool"
  assumes nature: "(\<forall> x. fallen x \<longrightarrow> capacity x)"
    and knowledge: "(\<forall> x. capacity x \<longrightarrow> science x)"
    and loss: "(\<forall> x. fallen x \<longrightarrow> \<not> charity x)"
    and friendship: "(\<forall> x. affective x \<longrightarrow> charity x)"
    and fault: "fallen subject"
    and partialGift: "disclosed subject admitted \<and> \<not> disclosed subject withheld"
    and receives: "(\<forall> a m. speculative a m \<longleftrightarrow> disclosed a m)"
  shows "(science subject \<and> \<not> affective subject) \<and> speculative subject admitted \<and> \<not> speculative subject withheld \<and> admitted \<noteq> withheld"
proof -
  have kn: "\<forall> x. fallen x \<longrightarrow> science x \<and> \<not> affective x" by (rule loss_of_charity_and_retention_of_natural_science[where naturalCapacity=capacity and charity=charity, OF nature knowledge loss friendship])
  with fault partialGift receives show ?thesis by metis
qed

end
