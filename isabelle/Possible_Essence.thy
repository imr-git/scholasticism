theory Possible_Essence
  imports DM_II_4 Substances31
begin

text \<open>I.1, paragraph 26 and II.4, paragraphs 5, 7 and 11--12, read with
  XXXI.2, paragraphs 1--4 and 7--11 and LIV.1, paragraphs 4--10. The capacity to be produced
  implies the capacity to exist. For the creature in question, actually
  existing requires that something produces it.\<close>
locale possible_essence =
  scope_tests direct real_being being_of_reason mere_aggregate substance immaterial in_category god
  + senses_of_being has_real_essence actually_exists
  for direct real_being being_of_reason mere_aggregate substance immaterial in_category
      has_real_essence actually_exists :: "'a \<Rightarrow> bool" and god :: 'a
begin

theorem unproduced_creature_in_scope:
  fixes produced_by :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes catalogue: "\<exists>p. adequate in_subject_matter (covers p)"
    and nominal: "\<And>z. real_being z \<longleftrightarrow> capable_of_existence z"
    and production: "actually_exists x \<longrightarrow> (\<exists>a. produced_by x a)"
    and unproduced: "\<not> (\<exists>a. produced_by x a)"
    and producible: "can_be_produced x"
    and intelligibility: "can_be_produced x \<longrightarrow> conceived_as_possible x"
    and aptitude: "can_be_produced x \<longrightarrow> capable_of_existence x"
    and reason_only: "thought_construct x \<longrightarrow> \<not> capable_of_existence x"
  shows "in_subject_matter x \<and> potential_only x \<and> conceived_as_possible x \<and> \<not> thought_construct x"
proof -
  have preproduction: "\<not> actually_exists x \<and> conceived_as_possible x"
    using possible_essence_before_production[where x=x and ProducedBy=produced_by
      and ActuallyOutsideCause=actually_exists and CanBeProduced=can_be_produced
      and IntelligibleAsPossible=conceived_as_possible,
      OF production unproduced intelligibility producible] .
  have scope: "adequate in_subject_matter real_being" using real_being_adequate[OF catalogue] .
  from preproduction scope nominal aptitude producible reason_only show ?thesis
    unfolding adequate_def potential_only_def by blast
qed

end
end
