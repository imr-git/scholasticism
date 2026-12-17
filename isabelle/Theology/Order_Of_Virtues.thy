theory Order_Of_Virtues
  imports Moral_Habit_Distinctions Moral_Virtue_Species Moral_Fruits
begin

lemma the_division_of_good_and_bad_habits_can_precede_the_study_of_their_causes:
  fixes good bad :: "'h" and kind :: "'h \<Rightarrow> 's" and fitsReason :: "'s \<Rightarrow> bool"
  assumes fitting: "fitsReason (kind good)" and opposed: "\<not> fitsReason (kind bad)"
  shows "kind good \<noteq> kind bad \<and> good \<noteq> bad"
  using virtue_and_vice_diverge_in_species[where species=kind and rationallyFitting=fitsReason and virtue=good and vice=bad, OF fitting opposed] by auto

lemma the_announced_inquiry_into_virtue_and_its_adjuncts_includes_operations:
  fixes a :: "'a" and produced fitting delightful finalAct fruit habit studied :: "'a \<Rightarrow> bool"
  assumes operation: "produced a \<and> fitting a \<and> finalAct a" and pleasure: "\<forall>x. fitting x \<longrightarrow> delightful x"
    and metaphor: "\<forall>x. produced x \<longrightarrow> finalAct x \<longrightarrow> delightful x \<longrightarrow> fruit x"
    and included: "\<And>x. fruit x \<Longrightarrow> studied x" and distinction: "\<And>x. finalAct x \<Longrightarrow> \<not> habit x"
  shows "studied a \<and> \<not> habit a \<and> \<not> (\<forall>x. studied x \<longrightarrow> habit x)"
  using a_spiritual_fruit_is_an_operation_of_its_principle[where producedBySpirit=produced and fitting=fitting and delightful=delightful and finalAct=finalAct and fruit=fruit and a=a, OF operation pleasure metaphor]
    included distinction operation by blast

lemma distinguishing_virtues_about_passions_does_not_assign_one_virtue_to_each_distinct_passion:
  fixes fear daring :: "'p" and measure :: "'p \<Rightarrow> 'm" and governs :: "'m \<Rightarrow> 'v"
  assumes opposed: "fear \<noteq> daring" and same: "measure fear = measure daring"
  shows "\<not> (\<forall>a b. governs (measure a) = governs (measure b) \<longrightarrow> a = b)"
  using opposite_passions_can_share_one_virtue[where measureOf=measure and governing=governs and fear=fear and daring=daring, OF opposed same] by blast

lemma registering_a_passion_kind_without_its_relation_to_reason_does_not_specify_the_virtue:
  fixes x y :: "'o" and passion :: "'o \<Rightarrow> 'p" and rational :: "'o \<Rightarrow> 'r" and virtue :: "'o \<Rightarrow> 'v"
  assumes same: "passion x = passion y" and different: "rational x \<noteq> rational y" and specifies: "\<forall>a b. virtue a = virtue b \<longrightarrow> rational a = rational b"
  shows "\<not> (\<exists>assign :: 'p \<Rightarrow> 'v. \<forall>a. assign (passion a) = virtue a)"
  using one_kind_of_passion_can_fall_under_several_virtues[where passionKind=passion and rationalRelation=rational and virtueKind=virtue and x=x and y=y, OF same different specifies] by metis

end
