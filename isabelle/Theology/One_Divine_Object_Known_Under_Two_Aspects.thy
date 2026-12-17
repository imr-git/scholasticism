theory One_Divine_Object_Known_Under_Two_Aspects
  imports Moral_Habit_Distinctions Moral_Theological_Virtues Moral_Virtue_Connection
begin

lemma the_same_faculty_can_be_perfected_by_two_specifically_distinct_habits:
  fixes species :: "'h \<Rightarrow> 's" and faculty :: "'h \<Rightarrow> 'f" and above :: "'h \<Rightarrow> bool"
  assumes seat: "faculty gift = faculty study" and supernatural: "above gift" and natural: "\<not> above study"
    and measure: "\<forall>x y. species x = species y \<longrightarrow> (above x \<longleftrightarrow> above y)"
  shows "faculty gift = faculty study \<and> species gift \<noteq> species study \<and> gift \<noteq> study"
proof -
  have d: "species gift \<noteq> species study" by (rule theological_and_natural_virtues_differ_in_species[OF supernatural natural measure])
  show ?thesis using seat d by auto
qed

lemma wisdom_and_theological_virtue_can_concern_the_same_god_under_distinct_formal_objects:
  fixes species :: "'h \<Rightarrow> 's" and formal :: "'s \<Rightarrow> 'm" and mode :: "'h \<Rightarrow> 'm" and referent :: "'h \<Rightarrow> 'g"
  assumes science: "referent wisdom = god" and revelation: "referent gift = god"
    and shape_rule: "\<forall>h. mode h = formal (species h)" and difference: "mode wisdom \<noteq> mode gift"
  shows "referent wisdom = referent gift \<and> species wisdom \<noteq> species gift \<and>
    \<not> (\<forall>h k. referent h = referent k \<longrightarrow> species h = species k)"
proof -
  have distinct: "species wisdom \<noteq> species gift" by (rule formal_object_distinguishes_habits[where object=mode and characteristic=formal and species=species and h=wisdom and k=gift, OF shape_rule difference])
  show ?thesis using distinct science revelation by metis
qed

lemma ordered_affections_rooted_in_love_can_belong_to_several_distinct_cardinal_habits:
  fixes affect :: "'h \<Rightarrow> 'a" and root :: "'a \<Rightarrow> 'l" and ordered :: "'a \<Rightarrow> bool" and love charity :: "'l \<Rightarrow> bool"
  assumes "courage \<noteq> justice" "\<forall>h. ordered (affect h)" "\<forall>a. ordered a \<longrightarrow> love (root a)" "love ordinary \<and> \<not> charity ordinary"
  shows "((ordered (affect courage) \<and> love (root (affect courage))) \<and>
    (ordered (affect justice) \<and> love (root (affect justice))) \<and> courage \<noteq> justice) \<and> \<not> (\<forall>l. love l \<longrightarrow> charity l)"
  using assms by blast

lemma dependence_on_charity_for_the_ultimate_end_can_coexist_with_a_different_proper_act:
  fixes infused prudent ordered hasCharity :: "'a \<Rightarrow> bool" and proper :: "'h \<Rightarrow> 'w"
  assumes acquired_gift: "infused a" and choice: "\<forall>x. infused x \<longrightarrow> prudent x"
    and principles: "\<forall>x. prudent x \<longrightarrow> ordered x" and love: "\<forall>x. ordered x \<longrightarrow> hasCharity x"
    and tasks: "proper habit \<noteq> proper charity"
  shows "hasCharity a \<and> habit \<noteq> charity \<and> proper habit \<noteq> proper charity"
proof -
  have needed: "hasCharity a" by (rule the_completely_virtuous_end_requires_charity[where infusedMoral=infused and infusedPrudence=prudent and rightUltimate=ordered and charity=hasCharity and a=a, OF acquired_gift choice principles love])
  show ?thesis using needed tasks by auto
qed

end
