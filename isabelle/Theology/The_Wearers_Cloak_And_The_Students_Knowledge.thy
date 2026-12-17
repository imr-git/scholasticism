theory The_Wearers_Cloak_And_The_Students_Knowledge
  imports Moral_Habit Personal_Belonging_And_Accidental_Union
begin

datatype having_example = ExampleKnowledge | ExampleHeight | ExampleCompanion | ExampleCloak
datatype having_mediation = ImmediateInherence | BondOfRelation | ExternalCovering
fun manner_of_having :: "having_example \<Rightarrow> having_mediation" where
  "manner_of_having ExampleKnowledge = ImmediateInherence"
| "manner_of_having ExampleHeight = ImmediateInherence"
| "manner_of_having ExampleCompanion = BondOfRelation"
| "manner_of_having ExampleCloak = ExternalCovering"

lemma the_common_use_of_having_and_even_immediate_inherence_do_not_identify_a_quality:
  shows "manner_of_having ExampleKnowledge = manner_of_having ExampleHeight \<and> ExampleKnowledge \<noteq> ExampleHeight \<and>
    manner_of_having ExampleCompanion \<noteq> manner_of_having ExampleCloak \<and>
    \<not> (\<forall>x. manner_of_having x = ImmediateInherence \<longrightarrow> x = ExampleKnowledge)"
proof -
  have different: "\<not> (\<forall>x. manner_of_having x = ImmediateInherence \<longrightarrow> x = ExampleKnowledge)"
  proof
    assume h: "\<forall>x. manner_of_having x = ImmediateInherence \<longrightarrow> x = ExampleKnowledge"
    from h[rule_format, of ExampleHeight] show False by simp
  qed
  then show ?thesis by simp
qed

lemma a_healthy_person_can_have_a_quality_without_having_the_external_equipment_of_a_wearer:
  fixes healthy qualified0 clothed :: "'p \<Rightarrow> bool" and covers :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "healthy p" "\<forall>x. healthy x \<longrightarrow> qualified0 x"
    "\<forall>x. clothed x \<longrightarrow> (\<exists>c. covers c x)" "\<forall>c. \<not> covers c p"
  shows "qualified0 p \<and> \<not> clothed p \<and> \<not> (\<forall>x. qualified0 x \<longrightarrow> clothed x)"
  using assms by blast

lemma good_and_bad_dispositions_can_both_be_qualities_in_the_sense_relevant_to_action:
  assumes disposes: "\<forall>x. habit x \<longrightarrow> disposition x" and stands: "\<forall>x. disposition x \<longrightarrow> manner x"
    and qualifies: "\<forall>x. manner x \<longrightarrow> quality x"
    and v: "habit virtue \<and> good virtue" and f: "habit vice \<and> \<not> good vice"
  shows "quality virtue \<and> quality vice \<and> \<not> (\<forall>x. quality x \<longrightarrow> good x)"
  using habit_in_the_qualitative_sense[OF disposes stands qualifies v[THEN conjunct1]]
    habit_in_the_qualitative_sense[OF disposes stands qualifies f[THEN conjunct1]] f by blast

lemma the_order_of_a_students_parts_in_place_does_not_determine_his_degree_of_knowledge:
  shows "let position = (\<lambda>s::bool \<times> bool. fst s); complete = (\<lambda>s::bool \<times> bool. snd s)
    in (position (False,False) = position (False,True) \<and> complete (False,False) \<noteq> complete (False,True)) \<and>
       (position (False,True) \<noteq> position (True,True) \<and> complete (False,True) = complete (True,True))"
  by (simp add: Let_def)

datatype ordering_aspect = PlaceAspect | PowerAspect | FormAspect
datatype ordering_gloss = BodilyPosition | IncipientAptitude | CompletedDisposition | PowersOfParts | QuantitativeFigure
fun sum_reading :: "ordering_aspect \<Rightarrow> ordering_gloss" where
  "sum_reading PlaceAspect = BodilyPosition" | "sum_reading PowerAspect = IncipientAptitude" | "sum_reading FormAspect = CompletedDisposition"
fun lecture_reading :: "ordering_aspect \<Rightarrow> ordering_gloss" where
  "lecture_reading PlaceAspect = BodilyPosition" | "lecture_reading PowerAspect = PowersOfParts" | "lecture_reading FormAspect = QuantitativeFigure"

lemma the_summa_and_the_metaphysics_lecture_share_the_spatial_case_but_distinguish_form_differently:
  shows "sum_reading PlaceAspect = lecture_reading PlaceAspect \<and> sum_reading PowerAspect \<noteq> lecture_reading PowerAspect \<and>
    sum_reading FormAspect \<noteq> lecture_reading FormAspect \<and> \<not> (\<forall>a. sum_reading a = lecture_reading a)"
proof -
  have different: "\<not> (\<forall>a. sum_reading a = lecture_reading a)"
  proof
    assume h: "\<forall>a. sum_reading a = lecture_reading a"
    from h[rule_format, of FormAspect] show False by simp
  qed
  then show ?thesis by simp
qed

lemma augustines_clothing_example_does_not_make_every_application_of_habitus_an_accidental_union:
  assumes w: "\<not> changed wisdom \<and> changesReceiver wisdom" and f: "changed food \<and> changesReceiver food"
    and r: "\<not> changed ring \<and> \<not> changesReceiver ring" and g: "changed garment \<and> \<not> changesReceiver garment"
    and i: "changed incarnation \<and> \<not> changesReceiver incarnation" and ext: "accidental garment" and personal: "\<not> accidental incarnation"
  shows "(changed garment \<and> \<not> changesReceiver garment \<and> accidental garment) \<and>
    (changed incarnation \<and> \<not> changesReceiver incarnation \<and> \<not> accidental incarnation) \<and>
    \<not> (\<forall>x. changed x \<longrightarrow> \<not> changesReceiver x \<longrightarrow> accidental x)"
  using the_garment_comparison_transfers_a_direction_of_change_without_transferring_accidental_union[OF w f r g i ext personal]
    i personal by blast

lemma a_quality_hard_to_displace_can_persist_through_one_change_and_still_be_lost:
  shows "let retained = (\<lambda>d::nat. d < 3) in retained 0 \<and> retained 1 \<and> \<not> retained 3 \<and> \<not> (\<forall>n. retained n)"
  by (simp add: Let_def; metis less_irrefl)

end
