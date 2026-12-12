theory The_Bearer_And_Terminus_Of_Birth_And_Its_Two_Measures
  imports Aquinas_TertiaNativity Degrees_Of_Merit_Its_Several_Grounds_And_The_First_Vision
begin

lemma an_unqualified_reading_of_the_divine_nature_being_born_would_make_nature_a_direct_bearer_of_birth:
  fixes divine human :: "'n"
    and saidBorn directBearer :: "'n \<Rightarrow> bool"
  assumes "saidBorn divine"
    "\<forall> n. saidBorn n \<longrightarrow> directBearer n"
    "directBearer divine \<longrightarrow> directBearer human"
  shows "directBearer divine \<and> directBearer human"
  using assms by blast

lemma what_is_said_of_the_son_under_a_divine_name_does_not_date_the_beginning_of_divinity:
  fixes before birth :: "'t"
    and divine human :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. divine t"
    "\<not> human before"
    "human birth"
  shows "(divine before \<and> \<not> human before) \<and> (divine birth \<and> human birth) \<and> \<not> (\<forall> t. divine t \<longrightarrow> human t)"
proof -
  have state: "(divine before \<and> \<not> human before) \<and> (divine birth \<and> human birth) \<and> before \<noteq> birth" by (rule a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity[OF assms])
  from state show ?thesis by blast
qed

lemma the_etymological_kinship_of_nature_and_birth_points_to_nature_as_subject_only_with_a_rule_identifying_named_features_and_bearers:
  fixes nature :: "'n"
    and nameRelated suppliesSubject :: "'n \<Rightarrow> bool"
  assumes "nameRelated nature"
    "\<forall> n. nameRelated n \<longrightarrow> suppliesSubject n"
  shows "suppliesSubject nature"
  using assms by blast

lemma when_a_change_takes_its_name_from_its_terminus_naming_does_not_select_its_subject:
  fixes birth :: "'e"
    and bearer terminus namedFrom :: "'e \<Rightarrow> 'k"
  assumes "bearer birth \<noteq> terminus birth"
    "\<forall> e. namedFrom e = terminus e"
  shows "namedFrom birth = terminus birth \<and> namedFrom birth \<noteq> bearer birth"
  using assms by auto

lemma using_absolute_beginning_as_the_sole_test_for_the_born_subject_would_select_the_human_nature_and_exclude_the_preexistent_person:
  fixes nature person :: "'s"
    and begins born :: "'s \<Rightarrow> bool"
  assumes "begins nature"
    "\<not> begins person"
    "\<forall> s. born s \<longleftrightarrow> begins s"
  shows "born nature \<and> \<not> born person"
  using assms by blast

lemma the_start_of_subsistence_in_a_nature_can_be_new_for_a_person_who_already_exists:
  fixes person :: "'p"
    and humanity :: "'n"
    and before birth :: "'t"
    and existsAt :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and subsistsIn :: "'p \<Rightarrow> 'n \<Rightarrow> 't \<Rightarrow> bool"
  assumes "existsAt person before"
    "\<not> subsistsIn person humanity before"
    "subsistsIn person humanity birth"
    "\<forall> p n t. subsistsIn p n t \<longrightarrow> existsAt p t"
  shows "(existsAt person before \<and> existsAt person birth) \<and> (\<not> subsistsIn person humanity before \<and> subsistsIn person humanity birth)"
  using assms by blast

lemma damascenes_identification_of_the_born_subject_as_hypostasis_excludes_assigning_that_role_to_a_nonsubsisting_form:
  fixes son form :: "'s"
    and subsists bornOfMother :: "'s \<Rightarrow> bool"
  assumes "bornOfMother son"
    "\<forall> s. bornOfMother s \<longrightarrow> subsists s"
    "\<not> subsists form"
  shows "subsists son \<and> \<not> bornOfMother form"
  using assms by blast

lemma birth_as_the_absolute_beginning_of_its_subject_would_be_inconsistent_with_the_eternal_existence_of_the_son:
  fixes son :: "'p"
    and bornTemporally existsBefore :: "'p \<Rightarrow> bool"
  assumes "existsBefore son"
    "\<forall> p. bornTemporally p \<longrightarrow> \<not> existsBefore p"
  shows "\<not> bornTemporally son"
  using assms by blast

lemma a_bodily_beginning_can_be_predicated_of_a_composite_without_dating_every_constituent_from_that_beginning:
  fixes body animatingPrinciple :: "'p"
    and before now :: "'t"
    and existsAt :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and bornTogether :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "existsAt animatingPrinciple before"
    "\<not> existsAt body before"
    "existsAt body now"
    "bornTogether animatingPrinciple body"
  shows "(bornTogether animatingPrinciple body \<and> animatingPrinciple \<noteq> body) \<and> \<not> (\<forall> a b. bornTogether a b \<longrightarrow> (existsAt a before \<longleftrightarrow> existsAt b before)) \<and> existsAt body now"
  using assms by auto

lemma perfection_would_exclude_a_temporal_birth_if_such_a_birth_were_always_needed_to_supply_a_lack_in_its_subject:
  fixes son :: "'p"
    and perfect bornTemporally needsForSelf :: "'p \<Rightarrow> bool"
  assumes "perfect son"
    "\<forall> p. perfect p \<longrightarrow> \<not> needsForSelf p"
    "\<forall> p. bornTemporally p \<longrightarrow> needsForSelf p"
  shows "\<not> bornTemporally son"
  using assms by blast

lemma an_act_freely_undertaken_for_others_has_a_final_cause_without_presupposing_a_deficiency_in_the_agent:
  fixes son :: "'p"
    and actsForOthers humanBirth lacksPerfection :: "'p \<Rightarrow> bool"
  assumes "actsForOthers son"
    "\<forall> p. actsForOthers p \<longrightarrow> humanBirth p"
    "\<not> lacksPerfection son"
  shows "(humanBirth son \<and> \<not> lacksPerfection son) \<and> \<not> (\<forall> p. humanBirth p \<longrightarrow> lacksPerfection p)"
  using assms by blast

lemma one_person_entails_only_one_birth_if_every_two_births_of_that_person_are_identical:
  fixes eternal temporal :: "'b"
    and subject :: "'b \<Rightarrow> 'p"
  assumes "subject eternal = subject temporal"
    "\<forall> a b. subject a = subject b \<longrightarrow> a = b"
  shows "eternal = temporal"
  using assms by blast

lemma a_single_bearer_and_distinct_termini_give_two_nativities_without_two_born_persons:
  fixes eternal temporal :: "'b"
    and bearer :: "'b \<Rightarrow> 'p"
    and terminus :: "'b \<Rightarrow> 'n"
  assumes "bearer eternal = bearer temporal"
    "terminus eternal \<noteq> terminus temporal"
  shows "(eternal \<noteq> temporal \<and> bearer eternal = bearer temporal) \<and> \<not> (\<forall> a b. bearer a = bearer b \<longrightarrow> a = b)"
  using assms by auto

lemma a_twice_reserved_for_temporal_repetitions_would_exclude_a_pair_containing_an_eternal_birth:
  fixes eternal temporal :: "'b"
    and inTime :: "'b \<Rightarrow> bool"
    and repeated :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "\<not> inTime eternal"
    "\<forall> a b. repeated a b \<longrightarrow> inTime a \<and> inTime b"
  shows "\<not> repeated eternal temporal"
  using assms by blast

lemma distinguishing_a_temporal_measure_from_an_eternal_measure_suffices_to_count_two_births_without_two_temporal_intervals:
  fixes eternal temporal :: "'b"
    and son :: "'p"
    and subject :: "'b \<Rightarrow> 'p"
    and inTime :: "'b \<Rightarrow> bool"
  assumes "subject eternal = son"
    "subject temporal = son"
    "\<not> inTime eternal"
    "inTime temporal"
  shows "(eternal \<noteq> temporal \<and> subject eternal = subject temporal) \<and> \<not> (inTime eternal \<and> inTime temporal)"
proof -
  have distinction: "eternal \<noteq> temporal \<and> subject eternal = subject temporal" by (rule eternal_and_temporal_nativities_of_one_subject_are_two_births[OF assms])
  from distinction assms(3) show ?thesis by blast
qed

lemma the_two_origins_named_by_damascene_admit_distinct_origins_and_a_unique_personal_referent:
  fixes paternal maternal :: "'b"
    and christ :: "'p"
    and refersTo :: "'b \<Rightarrow> 'p"
    and historical :: "'b \<Rightarrow> bool"
  assumes "refersTo paternal = christ"
    "refersTo maternal = christ"
    "\<not> historical paternal"
    "historical maternal"
  shows "refersTo paternal = refersTo maternal \<and> paternal \<noteq> maternal"
proof -
  from assms(3,4) have different: "paternal \<noteq> maternal" by auto
  show ?thesis by (rule two_origins_can_have_one_and_the_same_personal_subject[OF assms(1,2) different])
qed

end
