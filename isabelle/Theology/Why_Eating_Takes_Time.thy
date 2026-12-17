theory Why_Eating_Takes_Time
  imports The_Time_Of_Enjoyment_And_Its_Possession
begin

lemma successive_portions_of_a_meal_can_be_enjoyed_completely_at_each_stage:
  fixes amount :: "bool \<Rightarrow> nat"
  assumes moreEaten: "amount False < amount True" and portion: "\<And>t::bool. atTerm t"
    and varies: "\<And>t::bool. varying t" and complete: "\<forall>t. atTerm t \<longrightarrow> \<not> successive t"
    and byParts: "\<forall>t. intrinsic t \<longrightarrow> successive t"
    and clock: "\<And>t. varying t \<Longrightarrow> temporal t"
  shows "amount False \<noteq> amount True \<and> (\<forall>t. temporal t \<and> \<not> intrinsic t) \<and>
    \<not> (\<forall>t. temporal t \<longrightarrow> intrinsic t)"
proof -
  have each: "temporal t \<and> \<not> intrinsic t \<and> \<not> (\<forall>a. temporal a \<longrightarrow> intrinsic a)" for t
    by (rule duration_through_a_changing_possession_does_not_make_the_delight_successive_in_its_definition
      [where d=t and atTerm=atTerm and successive=successive and intrinsic=intrinsic and varies=varying and incidental=temporal, OF portion complete byParts varies clock])
  from moreEaten each show ?thesis by auto
qed

end
