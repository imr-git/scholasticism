theory A_Hundred_Pounds_And_The_Order_Of_Love
  imports Moral_Virtue Moral_Merit Lombard_Ends_Of_Love_Arguments
begin

lemma opposed_exercises_exclude_natural_fixity_from_the_perfection_of_a_rational_power:
  fixes virtue habitual :: "'h \<Rightarrow> bool" and rational fixed :: "'p \<Rightarrow> bool"
    and perfects :: "'h \<Rightarrow> 'p \<Rightarrow> bool" and possible :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes hv: "virtue v" and faculty: "\<forall>x. virtue x \<longrightarrow> (\<exists>p. rational p \<and> perfects x p)"
    and alternatives: "\<forall>p. rational p \<longrightarrow> (\<exists>a b. possible p a \<and> possible p b \<and> a \<noteq> b)"
    and unique: "\<forall>p. fixed p \<longrightarrow> (\<forall>a b. possible p a \<longrightarrow> possible p b \<longrightarrow> a = b)"
    and ways: "\<forall>x p. perfects x p \<longrightarrow> fixed p \<or> habitual x"
  shows "habitual v"
proof -
  have determination: "\<forall>x p. rational p \<longrightarrow> perfects x p \<longrightarrow> habitual x"
    using alternatives unique ways by blast
  show ?thesis by (rule human_virtue_perfects_rational_power_by_habit[OF hv faculty determination])
qed

lemma a_hundred_pounds_identifies_the_extreme_where_sixty_fits_two_different_capacities:
  "(\<forall>n::nat. (n \<le> 100 \<and> (\<forall>k. k \<le> 100 \<longrightarrow> k \<le> n)) = (n = 100)) \<and>
   ((60::nat) \<le> 60 \<and> (60::nat) \<le> 100 \<and> \<not> (100::nat) \<le> 60)"
  by (auto intro: antisym)

lemma two_acts_of_assent_can_concern_one_article_with_the_habit_retained_between_them:
  defines "hasFaith \<equiv> (\<lambda>_::nat. True)" and "assents \<equiv> (\<lambda>t::nat. t = 0 \<or> t = 2)"
    and "content \<equiv> (\<lambda>_::nat. True)"
  shows "(assents 0 \<and> assents 2 \<and> (0::nat) \<noteq> 2 \<and> content 0 = content 2) \<and>
    (hasFaith 1 \<and> \<not> assents 1) \<and> \<not> (\<forall>t. hasFaith t \<longrightarrow> assents t)"
  unfolding hasFaith_def assents_def content_def by (auto dest: spec[where x="1::nat"])

lemma a_single_good_use_cannot_determine_whether_the_pattern_of_choice_is_stable:
  defines "settled \<equiv> (\<lambda>_::bool. True)" and "occasional \<equiv> (\<lambda>t::bool. t)"
  shows "settled True = occasional True \<and> (\<forall>t. settled t = True) \<and>
    (\<exists>t. occasional t = False) \<and> settled \<noteq> occasional"
  unfolding settled_def occasional_def by (auto dest: fun_cong[where x=False])

lemma the_habit_can_persist_in_sleep_while_the_meritorious_deed_has_its_own_occasion:
  fixes habit :: "'t \<Rightarrow> bool" and performed :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
    and commanded directed merit :: "'a \<Rightarrow> bool"
  assumes retention: "habit asleep" and rest: "\<forall>x. \<not> performed asleep x"
    and work: "performed awake deed" and love: "commanded deed"
    and goal: "\<forall>x. commanded x \<longrightarrow> directed x"
    and grace: "\<forall>x. commanded x \<longrightarrow> directed x \<longrightarrow> merit x"
  shows "(\<exists>x. performed awake x \<and> merit x) \<and> habit asleep \<and>
    \<not> (\<exists>x. performed asleep x \<and> merit x) \<and> awake \<noteq> asleep"
proof -
  have "merit deed" by (rule charity_orders_acts_of_other_virtues_to_the_merited_end[OF love goal grace])
  then show ?thesis using retention rest work by blast
qed

lemma what_orders_the_pilgrims_love_need_not_fill_the_place_of_the_end_enjoyed:
  fixes loved enjoyed :: "'g \<Rightarrow> bool" and referred :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and through :: "'p \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes act: "through p v endGood" and worth: "loved v" and order: "referred v endGood"
    and distinct: "endGood \<noteq> v" and terminal: "\<forall>x y. enjoyed x \<longrightarrow> referred x y \<longrightarrow> y = x"
    and attained: "enjoyed endGood"
  shows "\<exists>g. through p g endGood \<and> loved g \<and> \<not> enjoyed g \<and> g \<noteq> endGood"
proof -
  have result: "(\<exists>g. through p g endGood \<and> loved g \<and> \<not> enjoyed g) \<and>
      \<not> (\<forall>g. through p g endGood \<longrightarrow> enjoyed g)"
    by (rule the_virtue_through_which_one_enjoys_the_end_need_not_itself_be_the_terminal_object[where pilgrim=p and virtue=v and beatitude=endGood and operatesThrough=through and lovedForItself=loved and referred=referred and enjoyed=enjoyed, OF act worth order distinct terminal])
  then show ?thesis using attained by blast
qed

lemma one_natural_power_fixed_to_one_effect_can_coexist_with_a_rational_power_open_to_two:
  defines "eligible \<equiv> (\<lambda>r e::bool. r = True \<or> e = False)"
  shows "(\<forall>a b. eligible False a \<longrightarrow> eligible False b \<longrightarrow> a = b) \<and>
    (eligible True True \<and> eligible True False \<and> True \<noteq> False)"
  unfolding eligible_def by simp

end
