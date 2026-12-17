theory The_Use_Of_A_Thing_Already_Made
  imports Moral_Delight_Causes Perceiving_The_Good_Already_Possessed
begin

lemma enjoyment_of_the_finished_work_has_witnesses_for_attainment_and_awareness:
  assumes pleasure: "enjoys person work" and attainment: "\<And>p g. enjoys p g \<Longrightarrow> \<exists>a. attains p g a"
    and knowledge: "\<forall>p g. enjoys p g \<longrightarrow> aware p g"
    and cognition: "\<forall>p g. aware p g \<longrightarrow> (\<exists>a. perceives p g a)"
  shows "\<exists>a b. attains person work a \<and> perceives person work b"
proof -
  have known: "\<exists>a. perceives person work a"
    by (rule pleasure_presupposes_an_operation[where delights=enjoys and knowsAttained=aware and knowsThrough=perceives
      and p=person and g=work, OF pleasure knowledge cognition])
  from known attainment pleasure show ?thesis by blast
qed

lemma seeing_the_same_good_before_and_after_news_of_ownership_leaves_its_delight_undetermined:
  shows "\<exists>(obj::bool \<Rightarrow> nat) (knowsObject::bool \<Rightarrow> bool) owns awareOfOwnership pleased.
    obj False = obj True \<and> (\<forall>t. knowsObject t \<and> owns t) \<and>
    (\<forall>t. pleased t \<longleftrightarrow> awareOfOwnership t) \<and> \<not> pleased False \<and> pleased True \<and>
    \<not> (\<exists>f. \<forall>t. pleased t \<longleftrightarrow> f (obj t))"
  by (rule exI[of _ "\<lambda>_. 1"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"],
    rule exI[of _ id], rule exI[of _ id]) auto

lemma the_use_of_a_finished_product_can_be_available_after_making_has_ceased:
  shows "\<exists>(makes::bool \<Rightarrow> bool) finished canUse usingNow enjoysHaving.
    makes False \<and> \<not> finished False \<and> \<not> makes True \<and> finished True \<and>
    canUse True \<and> \<not> usingNow True \<and> enjoysHaving True \<and>
    \<not> (\<forall>t. enjoysHaving t \<longrightarrow> makes t \<or> usingNow t)"
  by (rule exI[of _ Not], rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_. False"],
    rule exI[of _ id]) auto

lemma exceeding_the_measure_of_work_can_make_its_cessation_welcome:
  fixes measure early late :: nat
  assumes "early \<le> measure" "measure < late" "\<And>n. fitting n \<longleftrightarrow> n \<le> measure"
    "\<And>n. measure < n \<Longrightarrow> tiring n" "\<And>n. tiring n \<Longrightarrow> welcomesRest n"
  shows "fitting early \<and> \<not> fitting late \<and> tiring late \<and> welcomesRest late \<and> early \<noteq> late"
  using assms by auto

lemma a_pleasure_that_completes_an_activity_can_follow_it_as_a_distinct_effect:
  assumes fromWork: "causes working rejoicing" and completion: "perfects rejoicing working"
    and asym: "\<And>a b. causes a b \<Longrightarrow> \<not> causes b a"
  shows "causes working rejoicing \<and> working \<noteq> rejoicing \<and> \<not> causes rejoicing working"
proof -
  have h: "working \<noteq> rejoicing \<and> perfects rejoicing working \<and> \<not> causes rejoicing working"
    by (rule an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation
      [where activity=working and pleasure=rejoicing and causes=causes and completes=perfects, OF fromWork completion asym])
  from h fromWork show ?thesis by blast
qed

lemma an_inherent_good_can_be_enjoyed_without_deriving_its_possession_from_the_subjects_work:
  shows "\<exists>(possesses::bool \<Rightarrow> bool) acquiredBySelf aware rejoices.
    (\<forall>t. possesses t) \<and> (\<forall>t. rejoices t \<longleftrightarrow> possesses t \<and> aware t) \<and>
    rejoices True \<and> \<not> rejoices False \<and> (\<forall>t. \<not> acquiredBySelf t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"], rule exI[of _ id], rule exI[of _ id]) simp

end
