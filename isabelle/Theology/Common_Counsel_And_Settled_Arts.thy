theory Common_Counsel_And_Settled_Arts
  imports Moral_Counsel
begin

lemma joint_practical_counsel_can_recover_circumstances_no_single_named_participant_sees_together:
  fixes first second :: "'person"
    and one other :: "'circumstance"
    and notices :: "'person \<Rightarrow> 'circumstance \<Rightarrow> bool"
    and present :: "'person \<Rightarrow> bool"
  assumes assembly: "present first \<and> present second"
    and oneSeen: "notices first one \<and> \<not> notices second one"
    and otherSeen: "notices second other \<and> \<not> notices first other"
  shows "(((\<exists> p. present p \<and> notices p one)) \<and> ((\<exists> p. present p \<and> notices p other))) \<and> \<not> (notices first one \<and> notices first other) \<and> \<not> (notices second one \<and> notices second other) \<and> first \<noteq> second"
proof -
  have h: "(\<exists> p. present p \<and> notices p other) \<and> first \<noteq> second" by (rule counsel_collects_overlooked_circumstances[where notices=notices and inCouncil=present and first=first and second=second and c=other, OF assembly[THEN conjunct2] otherSeen[THEN conjunct1] otherSeen[THEN conjunct2]])
  with assembly oneSeen otherSeen show ?thesis by blast
qed

lemma a_law_or_an_anticipated_event_can_direct_action_without_being_produced_by_the_deliberator:
  fixes law event :: "'matter"
    and act avoid :: "'response"
    and directs :: "'matter \<Rightarrow> 'response \<Rightarrow> bool"
    and canDo :: "'response \<Rightarrow> bool"
    and controls relevant :: "'matter \<Rightarrow> bool"
  assumes statute: "directs law act \<and> canDo act \<and> \<not> controls law"
    and forecast: "directs event avoid \<and> canDo avoid \<and> \<not> controls event"
    and guidance: "(\<forall> m a. directs m a \<longrightarrow> canDo a \<longrightarrow> relevant m)"
  shows "(relevant law \<and> \<not> controls law) \<and> (relevant event \<and> \<not> controls event) \<and> \<not> ((\<forall> m. relevant m \<longrightarrow> controls m))"
using assms by blast

lemma counsel_for_another_can_be_grounded_in_friendship_or_in_working_through_another:
  fixes self friend assistant :: "'person"
    and friends directs concerns :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes affection: "friends self friend"
    and independentFriend: "\<not> directs self friend"
    and instrument: "directs self assistant"
    and union: "(\<forall> x y. friends x y \<longrightarrow> concerns x y)"
    and agency: "(\<forall> x y. directs x y \<longrightarrow> concerns x y)"
  shows "(concerns self friend \<and> concerns self assistant) \<and> friend \<noteq> assistant \<and> \<not> ((\<forall> x y. concerns x y \<longrightarrow> directs x y))"
using assms by metis

lemma settled_letter_strokes_and_negligible_differences_supply_two_grounds_for_immediate_judgment:
  fixes script small :: "'task"
    and fixed slight doubtful inquired rational :: "'task \<Rightarrow> bool"
  assumes question: "(\<forall> x. inquired x \<longrightarrow> doubtful x)"
    and determined: "(\<forall> x. fixed x \<longrightarrow> \<not> doubtful x)"
    and trivial: "(\<forall> x. slight x \<longrightarrow> \<not> doubtful x)"
    and writing: "fixed script \<and> rational script"
    and minor: "slight small \<and> \<not> fixed small \<and> rational small"
  shows "(rational script \<and> \<not> inquired script) \<and> (\<not> fixed small \<and> rational small \<and> \<not> inquired small) \<and> script \<noteq> small"
proof -
  have rule: "\<And>t. fixed t \<or> slight t \<Longrightarrow> \<not> inquired t"
    by (rule settled_or_negligible_matters_need_no_counsel[where settled=fixed and negligible=slight and doubtful=doubtful and debated=inquired, OF question determined trivial])
  with writing minor show ?thesis by blast
qed

lemma a_unique_means_can_still_admit_several_ways_of_using_it:
  fixes tool :: "'means"
    and one other :: "'mode"
    and available :: "'means \<Rightarrow> bool"
    and usable :: "'means \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes uniqueMeans: "(\<forall> m. available m \<longleftrightarrow> m = tool)"
    and alternatives: "usable tool one \<and> usable tool other"
    and distinct: "one \<noteq> other"
  shows "((\<forall> m n. available m \<longrightarrow> available n \<longrightarrow> m = n)) \<and> ((\<exists> m x y. available m \<and> usable m x \<and> usable m y \<and> x \<noteq> y)) \<and> \<not> ((\<forall> m x y. available m \<longrightarrow> usable m x \<longrightarrow> usable m y \<longrightarrow> x = y))"
using assms by metis

end
