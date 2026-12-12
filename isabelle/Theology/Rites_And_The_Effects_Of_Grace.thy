theory Rites_And_The_Effects_Of_Grace
  imports Moral_Ritual_Reasons Moral_Grace_Divisions Moral_Merit
begin

lemma classifying_a_rite_by_its_office_leaves_both_its_historical_and_figurative_ends_available:
  fixes offering :: "'rite"
    and office :: "'rite \<Rightarrow> 'office"
    and sacrifice :: "'office"
    and worship figures literal figurative :: "'rite \<Rightarrow> bool"
  assumes kind: "office offering = sacrifice"
    and twoEnds: "worship offering \<and> figures offering"
    and historical: "(\<forall> r. worship r \<longrightarrow> literal r)"
    and typological: "(\<forall> r. figures r \<longrightarrow> figurative r)"
  shows "((\<exists> r. office r = sacrifice \<and> literal r \<and> figurative r)) \<and> \<not> ((\<forall> r. office r = sacrifice \<longrightarrow> literal r \<longrightarrow> \<not> figurative r))"
proof -
  have "literal offering \<and> figurative offering" by (rule a_rite_can_admit_literal_and_figurative_reasons[where servesWorship=worship and signifiesChrist=figures and rite=offering, OF twoEnds historical typological])
  with kind show ?thesis by blast
qed

lemma justification_and_meritorious_work_can_exhibit_two_offices_of_the_same_habitual_gift:
  fixes gift :: "'gift"
    and heals supports operative cooperative :: "'gift \<Rightarrow> bool"
    and justifies bearsMerit :: "'gift \<Rightarrow> bool"
  assumes twoEffects: "justifies gift \<and> bearsMerit gift"
    and healing: "(\<forall> g. justifies g \<longrightarrow> heals g)"
    and assistance: "(\<forall> g. bearsMerit g \<longrightarrow> supports g)"
    and firstOffice: "(\<forall> g. heals g \<longrightarrow> operative g)"
    and secondOffice: "(\<forall> g. supports g \<longrightarrow> cooperative g)"
  shows "((\<exists> g. justifies g \<and> bearsMerit g \<and> operative g \<and> cooperative g)) \<and> \<not> ((\<forall> g. operative g \<longrightarrow> \<not> cooperative g))"
proof -
  have s: "heals gift \<and> supports gift" using twoEffects healing assistance by blast
  have both: "operative gift \<and> cooperative gift" by (rule one_habitual_gift_can_operate_and_cooperate_under_different_effects[where grace=gift and heals=heals and supportsFreeWork=supports, OF s firstOffice secondOffice])
  with twoEffects show ?thesis by blast
qed

lemma a_gift_enabling_merit_and_a_gift_earned_through_it_have_different_positions_in_the_order:
  fixes initial reward :: "'gift"
    and first earned hasEarlier :: "'gift \<Rightarrow> bool"
  assumes beginning: "first initial"
    and rewarded: "earned reward"
    and priority: "(\<forall> g. first g \<longrightarrow> \<not> hasEarlier g)"
    and graced: "(\<forall> g. earned g \<longrightarrow> hasEarlier g)"
  shows "\<not> earned initial \<and> \<not> first reward \<and> initial \<noteq> reward"
proof -
  have free: "\<not> earned initial" by (rule first_grace_cannot_be_the_reward_of_an_earlier_graced_work[where g=initial and first=first and hasEarlierGrace=hasEarlier, OF beginning priority graced])
  with rewarded priority graced show ?thesis by blast
qed

end
