theory Penance_And_The_Two_Histories_Of_A_Work
  imports Aquinas_TertiaRestorationAndParts
begin

lemma removing_the_present_obstacle_distinguishes_a_mortified_work_from_one_dead_at_the_outset:
 fixes mortified dead :: "'w" and begunInCharity formerObstacle currentObstacle :: "'w \<Rightarrow> bool"
 assumes firstOrigin: "begunInCharity mortified" and interruption: "formerObstacle mortified"
   and secondOrigin: "\<not> begunInCharity dead" and pardon: "\<not> currentObstacle mortified \<and> \<not> currentObstacle dead"
 shows "(\<not> meritCanBearFruit begunInCharity formerObstacle mortified \<and> meritCanBearFruit begunInCharity currentObstacle mortified) \<and>
   (\<not> meritCanBearFruit begunInCharity currentObstacle dead \<and> mortified \<noteq> dead)"
proof -
 have a: "\<not> meritCanBearFruit begunInCharity formerObstacle mortified \<and> meritCanBearFruit begunInCharity currentObstacle mortified"
   by (rule removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end[where work=mortified and formerlyInCharity=begunInCharity and earlierObstacle=formerObstacle and laterObstacle=currentObstacle, OF firstOrigin interruption conjunct1[OF pardon]])
 have b: "\<not> currentObstacle dead \<and> \<not> meritCanBearFruit begunInCharity currentObstacle dead"
   by (rule a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion[where work=dead and formerlyInCharity=begunInCharity and presentObstacle=currentObstacle, OF secondOrigin conjunct2[OF pardon]])
 show ?thesis using a b firstOrigin secondOrigin by blast
qed

end
