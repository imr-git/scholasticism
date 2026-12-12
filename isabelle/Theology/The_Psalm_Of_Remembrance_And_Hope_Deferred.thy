theory The_Psalm_Of_Remembrance_And_Hope_Deferred
  imports Moral_Delight_Causes
begin

datatype present_mode = RememberedMode | ExpectedMode | AttainedMode

fun presence_degree :: "present_mode \<Rightarrow> nat" where
  "presence_degree RememberedMode = 0" |
  "presence_degree ExpectedMode = 1" |
  "presence_degree AttainedMode = 2"

lemma the_order_of_presence_ranks_hope_between_recollection_and_actual_attainment:
  assumes measure: "\<forall>a b. presence_degree b < presence_degree a \<longrightarrow> greaterJoy a b"
  shows "greaterJoy AttainedMode ExpectedMode \<and> greaterJoy ExpectedMode RememberedMode \<and> greaterJoy AttainedMode RememberedMode"
proof -
  have first: "presence_degree ExpectedMode < presence_degree AttainedMode" by simp
  have second: "presence_degree RememberedMode < presence_degree ExpectedMode" by simp
  have order: "\<forall>x y z. presence_degree y < presence_degree x \<longrightarrow> presence_degree z < presence_degree y \<longrightarrow> presence_degree z < presence_degree x"
    using less_trans by blast
  show ?thesis by (rule present_possession_hope_and_memory[where closer="\<lambda>a b. presence_degree b < presence_degree a"
    and yieldsGreaterDelight=greaterJoy and actual=AttainedMode and hopeful=ExpectedMode and remembered=RememberedMode, OF first second measure order])
qed

lemma remembered_and_expected_goods_can_be_present_in_thought_without_present_or_future_possession:
  shows "\<exists>(recollect::bool \<Rightarrow> bool) expects acquiredNow eventuallyAcquired represented estimatedReach.
    (recollect False \<and> represented False \<and> \<not> acquiredNow False) \<and>
    (expects True \<and> represented True \<and> estimatedReach True \<and> \<not> acquiredNow True \<and> \<not> eventuallyAcquired True) \<and>
    \<not> (\<forall>g. estimatedReach g \<longrightarrow> eventuallyAcquired g)"
  by (rule exI[of _ Not], rule exI[of _ id], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. False"],
    rule exI[of _ "\<lambda>_. True"], rule exI[of _ id]) auto

lemma the_psalm_read_as_rejoicing_supplies_a_witness_that_a_report_of_groaning_alone_does_not:
  assumes psalm: "remembers psalmist \<and> rejoices psalmist" and paul: "command"
    and canFulfil: "command \<Longrightarrow> \<exists>p. hopes p \<and> rejoices p"
  shows "((\<exists>p. remembers p \<and> rejoices p) \<and> (\<exists>p. hopes p \<and> rejoices p)) \<and>
    (\<exists>(remembersAs::bool \<Rightarrow> bool) groans glad hopeful. (remembersAs False \<and> groans False) \<and>
    (hopeful True \<and> glad True) \<and> \<not> (\<exists>p. remembersAs p \<and> glad p))"
proof
  from psalm paul canFulfil show "(\<exists>p. remembers p \<and> rejoices p) \<and> (\<exists>p. hopes p \<and> rejoices p)" by blast
  show "\<exists>(remembersAs::bool \<Rightarrow> bool) groans glad hopeful. (remembersAs False \<and> groans False) \<and>
    (hopeful True \<and> glad True) \<and> \<not> (\<exists>p. remembersAs p \<and> glad p)"
    by (rule exI[of _ Not], rule exI[of _ Not], rule exI[of _ id], rule exI[of _ id]) auto
qed

lemma hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person:
  assumes "goodExpected g" "waiting g" "\<not> held g" "\<And>x. goodExpected x \<Longrightarrow> glad x"
    "\<And>x. waiting x \<Longrightarrow> \<not> held x \<Longrightarrow> grieves x"
  shows "glad g \<and> grieves g \<and> \<not> held g \<and> \<not> (\<forall>x. grieves x \<longrightarrow> \<not> glad x)"
  using assms by blast

lemma the_pleasure_of_loving_and_desiring_can_precede_any_prospect_of_attainment:
  shows "\<exists>(loves::bool \<Rightarrow> bool) longs hopes attainable enjoys.
    (\<forall>t. hopes t \<longleftrightarrow> longs t \<and> attainable t) \<and>
    (loves False \<and> longs False \<and> enjoys False \<and> \<not> hopes False) \<and>
    (loves True \<and> longs True \<and> enjoys True \<and> hopes True)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id],
    rule exI[of _ "\<lambda>_. True"]) simp

end
