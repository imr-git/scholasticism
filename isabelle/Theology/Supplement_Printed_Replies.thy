theory Supplement_Printed_Replies
  imports Contrition Aquinas_SupplementKeys
begin

lemma an_act_with_one_origin_cannot_acquire_a_different_eliciting_habit:
  fixes begins :: "'act \<Rightarrow> nat \<Rightarrow> bool"
  assumes "begins prior t" "\<not> available graced t" "formed_from formed graced"
    "\<And>a h. formed_from a h \<Longrightarrow> \<exists>u. begins a u \<and> available h u"
    "\<And>a i j. begins a i \<Longrightarrow> begins a j \<Longrightarrow> i = j"
  shows "\<not> formed_from prior graced \<and> prior \<noteq> formed" using assms by metis

lemma acquiring_a_form_on_a_later_occasion_can_leave_origin_fixed:
  "\<exists>(has_form :: nat \<Rightarrow> bool) (begins :: nat \<Rightarrow> bool). \<not> has_form 0 \<and> has_form 1 \<and> begins 0 \<and> \<not> begins 1 \<and>
    (\<forall>i j. begins i \<longrightarrow> begins j \<longrightarrow> i = j)"
  by (rule exI[of _ "\<lambda>t. 0 < t"], rule exI[of _ "\<lambda>t. t = 0"], auto)

lemma equality_in_order_and_unequal_jurisdiction_distinguish_two_forums:
  assumes eq: "order_of confessor = order_of superior" and allowed: "commission superior confessor"
    and keys: "\<And>p. order_of p = order_of superior \<Longrightarrow> commission superior p \<Longrightarrow> confessional_authority p superior"
    and censure: "\<And>p q. may_censure p q \<Longrightarrow> external_jurisdiction p q" and limit: "\<not> external_jurisdiction confessor superior"
  shows "order_of confessor = order_of superior \<and> confessional_authority confessor superior \<and> \<not> may_censure confessor superior"
  using assms by blast

lemma retaining_the_principal_instruments_of_an_act_leaves_the_sites_distinct:
  "\<exists>(acts_with :: bool \<Rightarrow> bool) (affected :: bool \<Rightarrow> bool) (site_of_act :: bool) (site_of_penalty :: bool).
    (\<forall>i. acts_with i \<and> affected i) \<and> site_of_act \<noteq> site_of_penalty"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ False], rule exI[of _ True], simp)

lemma an_immanent_penalty_during_life_leaves_the_site_after_death_open:
  "\<exists>(disorder :: bool \<Rightarrow> bool) (penalty :: bool \<Rightarrow> bool) (later1 :: bool \<Rightarrow> bool) (later2 :: bool \<Rightarrow> bool).
    disorder True \<and> (\<forall>p. disorder p \<longrightarrow> penalty p) \<and> penalty True \<and> later1 True \<noteq> later2 True"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. True"], simp)

end
