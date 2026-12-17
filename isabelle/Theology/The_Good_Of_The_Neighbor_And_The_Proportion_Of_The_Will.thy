theory The_Good_Of_The_Neighbor_And_The_Proportion_Of_The_Will
  imports Moral_Virtue_Subjects Moral_Theological_Virtues Justice_As_Virtue
begin

lemma natural_sufficiency_for_a_proportionate_good_does_not_cover_every_good_one_must_will:
  fixes native needs :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes proportionate: "native person own" and beyond: "\<not> native person other"
    and adequate: "\<forall>p g. \<not> needs p g \<longrightarrow> native p g" and sufficient: "\<not> needs person own"
  shows "own \<noteq> other \<and> (\<not> needs person own \<and> needs person other) \<and> \<not> (\<forall>g. \<not> needs person g)"
proof -
  have need: "needs person other"
    by (rule will_needs_virtue_for_goods_beyond_its_proportion[where native=native and requiresVirtue=needs and divineGood=other and p=person, OF beyond adequate])
  then show ?thesis using proportionate beyond sufficient by blast
qed

lemma the_gift_directing_a_person_to_divine_beatitude_exceeds_a_merely_natural_principle:
  fixes natural :: "'p \<Rightarrow> bool" and directs :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and withinNature :: "'g \<Rightarrow> bool"
  assumes above: "\<not> withinNature beatitude" and proportion: "\<forall>p g. natural p \<longrightarrow> directs p g \<longrightarrow> withinNature g"
    and gift: "\<exists>p. directs p beatitude"
  shows "(\<exists>p. directs p beatitude \<and> \<not> natural p) \<and> \<not> (\<forall>p. directs p beatitude \<longrightarrow> natural p)"
proof -
  have some: "\<exists>p. directs p beatitude \<and> \<not> natural p"
    by (rule supernatural_end_requires_a_superadded_principle[where natural=natural and directs=directs and withinNature=withinNature and beatitude=beatitude, OF above proportion gift])
  then show ?thesis by blast
qed

lemma the_debt_considered_as_owed_to_another_exceeds_the_range_of_merely_sensible_appetite:
  fixes reaches :: "'p \<Rightarrow> 'o \<Rightarrow> bool" and sensible :: "'o \<Rightarrow> bool"
  assumes scope: "\<forall>x. reaches sense x \<longrightarrow> sensible x" and relational: "\<not> sensible debt"
    and canWill: "reaches will debt"
  shows "reaches will debt \<and> \<not> reaches sense debt \<and> will \<noteq> sense"
proof -
  have excluded: "\<not> reaches sense debt"
    by (rule a_relational_object_requires_the_appetite_informed_by_reason[where reaches=reaches and sensible=sensible and senseAppetite=sense and dueRelation=debt, OF scope relational])
  then show ?thesis using canWill by blast
qed

datatype deed_kind = ModerateFear | RenderDebt | LoveGod
datatype special_subject = SenseAppetite | Will
fun seat_for :: "deed_kind \<Rightarrow> special_subject" where
  "seat_for ModerateFear = SenseAppetite" | "seat_for RenderDebt = Will" | "seat_for LoveGod = Will"

lemma every_deed_in_the_example_is_voluntary_although_only_some_call_for_a_special_virtue_in_will:
  fixes voluntary :: "deed_kind \<Rightarrow> bool"
  defines v: "voluntary \<equiv> (\<lambda>d. True)"
  shows "(\<forall>d. voluntary d) \<and> seat_for ModerateFear \<noteq> Will \<and> seat_for RenderDebt = Will \<and>
    seat_for LoveGod = Will \<and> \<not> (\<forall>d. voluntary d \<longrightarrow> seat_for d = Will)"
proof -
  have example: "voluntary ModerateFear \<and> seat_for ModerateFear \<noteq> Will" unfolding v by simp
  hence counter: "\<not> (\<forall>d. voluntary d \<longrightarrow> seat_for d = Will)" by blast
  show ?thesis using counter unfolding v by simp
qed

datatype virtue_kind = Justice | Charity | Courage
fun in_will :: "virtue_kind \<Rightarrow> bool" where
  "in_will Justice = True" | "in_will Charity = True" | "in_will Courage = False"
fun theological :: "virtue_kind \<Rightarrow> bool" where
  "theological Charity = True" | "theological Justice = False" | "theological Courage = False"
fun moral :: "virtue_kind \<Rightarrow> bool" where
  "moral Justice = True" | "moral Courage = True" | "moral Charity = False"

lemma sharing_will_as_subject_does_not_erase_the_theological_exception_to_moral_classification:
  "in_will Justice \<and> in_will Charity \<and> (\<forall>v. in_will v \<longrightarrow> \<not> theological v \<longrightarrow> moral v) \<and>
   \<not> (\<forall>v. in_will v \<longrightarrow> moral v)"
proof -
  have restricted: "\<forall>v. in_will v \<longrightarrow> \<not> theological v \<longrightarrow> moral v" by (intro allI; rename_tac v; case_tac v; simp)
  have example: "in_will Charity \<and> \<not> moral Charity" by simp
  hence counter: "\<not> (\<forall>v. in_will v \<longrightarrow> moral v)" by blast
  show ?thesis using restricted counter by simp
qed

lemma the_perfection_required_in_the_moved_power_gives_a_lower_bound_in_its_mover:
  fixes moved mover needed :: nat
  assumes order: "moved < mover" and level: "needed \<le> moved"
  shows "needed < mover \<and> \<not> mover \<le> moved"
  using order level by arith

end
