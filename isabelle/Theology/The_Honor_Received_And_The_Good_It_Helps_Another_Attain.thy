theory The_Honor_Received_And_The_Good_It_Helps_Another_Attain
  imports The_Desert_Of_Honor_Office_And_The_End_Of_Recognition_Disputed
begin

lemma the_same_public_honor_can_be_received_with_an_appetite_ordered_to_others_good_or_one_resting_in_the_honor:
  fixes servant selfSeeker :: "'p" and award :: "'p \<Rightarrow> 't" and benefit :: "'p \<Rightarrow> bool"
  assumes same: "award servant = award selfSeeker" and otherGood: "benefit servant" and rests: "\<not> benefit selfSeeker"
  shows "\<not> (\<exists>judge :: 't \<Rightarrow> bool. \<forall>p. judge (award p) = ordered_desire_for_honor True True (benefit p))"
proof
  assume "\<exists>judge :: 't \<Rightarrow> bool. \<forall>p. judge (award p) = ordered_desire_for_honor True True (benefit p)"
  then obtain judge where reads: "\<forall>p. judge (award p) = ordered_desire_for_honor True True (benefit p)" by blast
  have cases: "\<not> ordered_desire_for_honor True True False \<and> ordered_desire_for_honor True True True"
    using a_fitting_desire_for_recognition_requires_desert_reference_to_god_and_reference_to_others_good by blast
  have first: "judge (award servant)" using reads[rule_format, of servant] otherGood cases by simp
  have second: "\<not> judge (award selfSeeker)" using reads[rule_format, of selfSeeker] rests cases by simp
  from first second same show False by simp
qed

end
