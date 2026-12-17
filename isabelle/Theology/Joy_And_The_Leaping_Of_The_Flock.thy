theory Joy_And_The_Leaping_Of_The_Flock
  imports Moral_Delight The_Food_Desired_And_The_Reason_For_Desiring_It
begin

lemma animal_pleasure_makes_the_inclusion_of_joy_among_pleasures_strict:
  assumes delighted: "pleasure animal" and nonrational: "\<not> approves animal"
    and criterion: "\<forall>p. joy p \<longrightarrow> approves p" and species: "\<And>p. joy p \<Longrightarrow> pleasure p"
  shows "(\<forall>p. joy p \<longrightarrow> pleasure p) \<and> \<not> (\<forall>p. pleasure p \<longrightarrow> joy p) \<and> \<not> joy animal"
proof -
  have strict: "\<not> (\<forall>p. pleasure p \<longrightarrow> joy p)"
    by (rule pleasure_is_wider_than_joy[where pleasures=pleasure and rationalApproves=approves
      and rejoices=joy and animal=animal, OF delighted nonrational criterion])
  from strict species nonrational criterion show ?thesis by blast
qed

lemma sharing_the_description_of_an_attained_good_does_not_erase_the_difference_of_appraisal:
  assumes "has first \<and> enjoys first" "\<not> approves first" "has second \<and> enjoys second \<and> approves second"
    "\<And>g. rejoices g \<longleftrightarrow> enjoys g \<and> approves g"
  shows "(has first \<and> enjoys first \<and> \<not> rejoices first) \<and> rejoices second \<and> first \<noteq> second"
  using assms by blast

lemma uniqueness_of_the_terminus_of_each_movement_does_not_identify_the_rest_of_distinct_movements:
  shows "\<exists>endOf::bool \<Rightarrow> bool. (\<forall>m. \<exists>!e. endOf m = e) \<and> endOf False \<noteq> endOf True"
  by (rule exI[of _ id]) simp

lemma shared_outward_exultation_does_not_identify_rational_joy_in_every_bearer:
  shows "\<exists>(leaps::bool \<Rightarrow> bool) expansive glad. (leaps True \<and> expansive True \<and> glad True) \<and>
    (leaps False \<and> \<not> glad False) \<and> \<not> (\<forall>p. leaps p \<longrightarrow> glad p)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id]) auto

lemma the_material_good_alone_cannot_identify_which_of_two_delights_includes_rational_appraisal:
  assumes same: "obj sensory = obj rational" and merelySensory: "\<not> appraised sensory" and withReason: "appraised rational"
  shows "sensory \<noteq> rational \<and> \<not> (\<exists>rule. \<forall>a. appraised a \<longleftrightarrow> rule (obj a))"
  by (rule the_object_alone_does_not_determine_whether_an_appraisal_was_deliberative[where
    target=obj and hunger=sensory and preference=rational and deliberates=appraised, OF same merelySensory withReason])

end
