theory The_Man_Who_Today_Became_White
  imports Concrete_Predication
begin

lemma the_davidic_descent_of_the_relative_pronouns_referent_presupposes_the_same_son:
  assumes "referent = son" "\<forall>t. isSon son t" "begins_between (fromDavid referent)"
  shows "begins_between (fromDavid son) \<and> (isSon referent True \<and> fromDavid referent True) \<and>
    \<not> begins_between (isSon referent)"
  using assms by (auto simp: begins_between_def)

lemma the_two_orders_of_augustines_composition_leave_person_and_deity_without_beginning:
  assumes eternal: "\<And>t. divine t" and existing: "\<And>t. existsAt t" and human: "begins_between human"
  shows "(begins_between (\<lambda>t. human t \<and> divine t) \<and> begins_between (\<lambda>t. divine t \<and> human t)) \<and>
    (\<not> begins_between existsAt \<and> \<not> begins_between divine)"
  using beginning_of_a_conjunction_and_beginning_of_deity_differ[where human=human and divine=divine, OF eternal human] existing eternal
  unfolding begins_between_def by blast

lemma the_equivalence_of_deification_and_becoming_god_respects_the_scope_of_becoming:
  assumes eternal: "\<And>t. divine t" and human: "begins_between human"
    and personal: "personal \<longleftrightarrow> begins_between divine"
    and composite: "composite \<longleftrightarrow> begins_between (\<lambda>t. human t \<and> divine t)"
  shows "composite \<and> \<not> personal \<and> \<not> (composite \<longleftrightarrow> personal)"
  using beginning_of_a_conjunction_and_beginning_of_deity_differ[where human=human and divine=divine, OF eternal human] personal composite by blast

lemma socrates_can_today_become_white_without_the_white_thing_today_becoming_human:
  shows "\<exists>human white :: bool \<Rightarrow> bool. human False \<and> human True \<and> white True \<and>
    begins_between white \<and> \<not> begins_between human"
  by (rule exI[of _ "\<lambda>_::bool. True"], rule exI[of _ "\<lambda>t::bool. t"]) (simp add: begins_between_def)

lemma the_two_subjects_reading_reverses_the_new_relation_while_keeping_the_bearers_distinct:
  assumes "man \<noteq> word" "\<And>t x y. joined t x y \<Longrightarrow> joined t y x" "begins_between (\<lambda>t. joined t man word)"
  shows "begins_between (\<lambda>t. joined t word man) \<and> man \<noteq> word"
  using assms unfolding begins_between_def by blast

lemma a_first_human_bearer_who_is_divine_makes_the_general_predication_new:
  assumes "\<forall>p. human p False \<longrightarrow> \<not> divine p False" "\<forall>t. divine word t" "human word True"
  shows "begins_between (\<lambda>t. \<exists>p. human p t \<and> divine p t) \<and> \<not> begins_between (divine word)"
  using assms unfolding begins_between_def by blast

end
