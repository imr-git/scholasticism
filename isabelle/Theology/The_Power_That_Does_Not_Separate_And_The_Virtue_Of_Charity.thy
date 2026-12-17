theory The_Power_That_Does_Not_Separate_And_The_Virtue_Of_Charity
  imports Friendship_And_Participation_Disputed
begin

lemma the_power_that_cannot_separate_from_charity_and_the_affection_that_unites_to_god_have_distinct_roles_in_romans:
  fixes r powerCase love :: "'reading"
    and worldly otherVirtue ownVirtue overcomes helps joins separates charity upright :: "'reading \<Rightarrow> bool"
  assumes interpretations: "\<forall>x. worldly x \<or> otherVirtue x \<or> ownVirtue x"
    and inferior: "\<forall>x. worldly x \<longrightarrow> \<not> overcomes x"
    and wouldPrevail: "\<forall>x. worldly x \<longrightarrow> separates x \<longrightarrow> overcomes x"
    and supports: "\<forall>x. otherVirtue x \<longrightarrow> helps x"
    and unites: "\<forall>x. ownVirtue x \<longrightarrow> joins x"
    and helpful: "\<forall>x. helps x \<longrightarrow> \<not> separates x"
    and uniting: "\<forall>x. joins x \<longrightarrow> \<not> separates x"
    and worldlyCase: "worldly powerCase \<and> \<not> charity powerCase"
    and givenLove: "charity love"
    and scholastic: "\<forall>x. charity x \<longrightarrow> upright x \<and> joins x"
  shows "(\<not> separates r \<and> (otherVirtue r \<longrightarrow> helps r) \<and> (ownVirtue r \<longrightarrow> joins r)) \<and> \<not> (\<forall>x. \<not> separates x \<longrightarrow> charity x) \<and> (\<exists>x. upright x \<and> joins x)"
proof -
 have source: "\<And>x. \<not> separates x \<and> (otherVirtue x \<longrightarrow> helps x) \<and> (ownVirtue x \<longrightarrow> joins x)"
  using a_worldly_power_and_an_upright_disposition_fail_to_separate_from_god_on_different_grounds_in_augustines_reading_of_romans[where worldly=worldly and otherVirtue=otherVirtue and ownVirtue=ownVirtue and overcomes=overcomes and helps=helps and joins=joins and separates=separates] interpretations inferior wouldPrevail supports unites helpful uniting by blast
 note witness = augustine_attributes_the_union_with_god_to_a_right_affection_of_love[where affectionOfCharity=charity and rightlyDirected=upright and unitesToGod=joins and love=love, OF givenLove scholastic]
 show ?thesis using source[of r] source[of powerCase] worldlyCase witness by blast
qed

lemma the_affection_that_unites_to_god_reaches_the_divine_rule_under_the_premise_supplied_in_the_answer:
  fixes love :: "'quality"
    and charity joins upright reaches goodOperation :: "'quality \<Rightarrow> bool"
  assumes present: "charity love"
    and testimony: "\<forall>q. charity q \<longrightarrow> upright q \<and> joins q"
    and measure: "\<forall>q. joins q \<longrightarrow> reaches q"
    and goodness: "\<forall>q. reaches q \<longrightarrow> goodOperation q"
  shows "upright love \<and> reaches love \<and> goodOperation love"
proof -
 have joined: "joins love" using testimony[rule_format, OF present] by blast
 note operation = union_with_the_divine_rule_meets_the_measure_of_virtue[where unitesWithGod=joins and reachesRule=reaches and goodOperation=goodOperation and charity=love, OF joined measure goodness]
 show ?thesis using testimony[rule_format, OF present] measure[rule_format, OF joined] operation by blast
qed

end
