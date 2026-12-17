theory The_Subject_Persistence_And_Extent_Of_Character
  imports From_The_Incarnate_Word_To_The_Sacramental_Rite The_Mark_Of_Worship_And_Its_Foundation_In_A_Power
begin

lemma a_disposition_would_be_in_the_essence_with_grace_if_every_disposition_had_the_subject_of_its_remote_end:
  fixes mark grace :: "'e"
    and essence :: "'s"
    and disposesTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and seated :: "'e \<Rightarrow> 's \<Rightarrow> bool"
  assumes "disposesTo mark grace"
    "seated grace essence"
    "\<forall> x y s. disposesTo x y \<longrightarrow> seated y s \<longrightarrow> seated x s"
  shows "seated mark essence"
  using assms by blast

lemma the_proximate_object_of_an_operative_designation_determines_its_subject_even_where_grace_enables_worthy_exercise:
  fixes mark :: "'e"
    and faculty :: "'f"
    and ordersToOperation dependsOnGrace :: "'e \<Rightarrow> bool"
    and fitted :: "'f \<Rightarrow> bool"
    and seated :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "ordersToOperation mark"
    "fitted faculty"
    "\<forall> x f. ordersToOperation x \<longrightarrow> fitted f \<longrightarrow> seated x f"
    "dependsOnGrace mark"
  shows "seated mark faculty \<and> dependsOnGrace mark"
proof -
  have subject: "seated mark faculty" by (rule an_operative_designation_belongs_to_the_power_from_which_the_act_proceeds[where character=mark and faculty=faculty and ordersToOperation=ordersToOperation and subjectForOperativeMark=fitted and seatedIn=seated, OF assms(1-3)])
  from subject assms(4) show ?thesis by blast
qed

lemma restricting_what_a_faculty_can_receive_to_habits_and_dispositions_would_exclude_the_character_on_the_previous_classification:
  fixes mark :: "'e"
    and inFaculty habit disposition :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. inFaculty x \<longrightarrow> habit x \<or> disposition x"
    "\<not> habit mark \<and> \<not> disposition mark"
  shows "\<not> inFaculty mark"
  using assms by blast

lemma a_spiritual_capacity_received_from_outside_need_not_be_a_natural_power_proceeding_from_essence:
  fixes mark :: "'e"
    and givenFromWithout intrinsicPower perfectsFaculty :: "'e \<Rightarrow> bool"
  assumes "givenFromWithout mark"
    "\<forall> x. givenFromWithout x \<longrightarrow> \<not> intrinsicPower x"
    "perfectsFaculty mark"
  shows "(\<not> intrinsicPower mark \<and> perfectsFaculty mark) \<and> \<not> (\<forall> x. perfectsFaculty x \<longrightarrow> intrinsicPower x)"
  using assms by blast

lemma ruling_out_both_cognitive_and_appetitive_seats_eliminates_the_faculties_only_on_the_given_division:
  fixes mark :: "'e"
    and inFaculty inCognition inAppetite :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. inFaculty x \<longrightarrow> inCognition x \<or> inAppetite x"
    "\<not> inCognition mark \<and> \<not> inAppetite mark"
  shows "\<not> inFaculty mark"
  using assms by blast

lemma the_profession_of_faith_in_worship_supplies_the_cognitive_relation_of_the_mark:
  fixes mark :: "'e"
    and directsWorship ordersToProfession inCognition :: "'e \<Rightarrow> bool"
  assumes "directsWorship mark"
    "\<forall> x. directsWorship x \<longrightarrow> ordersToProfession x"
    "\<forall> x. ordersToProfession x \<longrightarrow> inCognition x"
  shows "ordersToProfession mark \<and> inCognition mark"
  using assms by blast

lemma the_definition_using_the_image_locates_the_mark_in_the_powers_under_the_given_account_of_that_image:
  fixes mark :: "'e"
    and accordingToImage inPowers :: "'e \<Rightarrow> bool"
  assumes "accordingToImage mark"
    "\<forall> x. accordingToImage x \<longrightarrow> inPowers x"
  shows "inPowers mark"
  using assms by blast

lemma inferring_loss_of_character_from_loss_of_grace_requires_persistence_to_track_the_rank_of_perfection:
  fixes mark grace :: "'e"
    and lessPerfect :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and losable :: "'e \<Rightarrow> bool"
  assumes "lessPerfect mark grace"
    "losable grace"
    "\<forall> x y. lessPerfect x y \<longrightarrow> losable y \<longrightarrow> losable x"
  shows "losable mark"
  using assms by blast

lemma the_characters_derivation_from_the_eternal_priesthood_assigns_persistence_by_a_different_rule_from_grace:
  fixes mark gift :: "'e"
    and fromEternalPriesthood subjectPersists indelible :: "'e \<Rightarrow> bool"
  assumes "fromEternalPriesthood mark"
    "subjectPersists mark"
    "\<forall> x. fromEternalPriesthood x \<longrightarrow> subjectPersists x \<longrightarrow> indelible x"
    "\<not> indelible gift"
  shows "indelible mark \<and> mark \<noteq> gift"
proof -
  have remains: "indelible mark" by (rule a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility[where mark=mark and derivesFromEternalPriesthood=fromEternalPriesthood and subjectPersists=subjectPersists and indelible=indelible, OF assms(1-3)])
  from remains assms(4) show ?thesis by auto
qed

lemma apostasy_would_erase_a_mark_if_its_presence_required_continued_profession_of_the_assigned_worship:
  fixes apostate :: "'p"
    and professes marked :: "'p \<Rightarrow> bool"
  assumes "\<not> professes apostate"
    "\<forall> p. marked p \<longrightarrow> professes p"
  shows "\<not> marked apostate"
  using assms by blast

lemma the_unchanged_baptism_of_a_returning_recipient_is_compatible_with_the_need_for_reconciliation:
  fixes returning :: "'p"
    and christForm valid separated reconcile baptizeAgain :: "'p \<Rightarrow> bool"
  assumes "christForm returning"
    "separated returning"
    "\<forall> p. christForm p \<longrightarrow> valid p"
    "\<forall> p. valid p \<longrightarrow> \<not> baptizeAgain p"
    "\<forall> p. separated p \<longrightarrow> reconcile p"
  shows "valid returning \<and> reconcile returning \<and> \<not> baptizeAgain returning"
  by (rule a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required[where returning=returning and christForm=christForm and valid=valid and alienated=separated and reconcile=reconcile and baptizeAgain=baptizeAgain, OF assms(1-5)])

lemma cessation_of_exterior_worship_would_remove_the_mark_if_its_only_end_were_the_continuation_of_such_acts:
  fixes glory :: "'s"
    and exteriorCult markRemains :: "'s \<Rightarrow> bool"
  assumes "\<not> exteriorCult glory"
    "\<forall> s. markRemains s \<longrightarrow> exteriorCult s"
  shows "\<not> markRemains glory"
  using assms by blast

lemma a_common_end_of_exterior_acts_can_persist_after_the_acts_cease_and_have_different_consequences_for_their_bearers:
  fixes good bad :: "'p"
    and marked faithful honor shame :: "'p \<Rightarrow> bool"
  assumes "marked good \<and> faithful good"
    "marked bad \<and> \<not> faithful bad"
    "\<forall> p. marked p \<longrightarrow> faithful p \<longrightarrow> honor p"
    "\<forall> p. marked p \<longrightarrow> \<not> faithful p \<longrightarrow> shame p"
  shows "honor good \<and> shame bad \<and> good \<noteq> bad"
  using assms by metis

lemma augustines_recognition_of_an_existing_mark_supports_nonrepetition_on_reconciliation:
  fixes minister :: "'p"
    and remainsOrdained mayExercise needsReordination :: "'p \<Rightarrow> bool"
  assumes "remainsOrdained minister"
    "\<not> mayExercise minister"
    "\<forall> p. remainsOrdained p \<longrightarrow> \<not> needsReordination p"
  shows "\<not> needsReordination minister \<and> \<not> (\<forall> p. remainsOrdained p \<longrightarrow> mayExercise p)"
  by (rule retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return[where returning=minister and remainsOrdained=remainsOrdained and mayExercise=mayExercise and needsReordination=needsReordination, OF assms(1-3)])

lemma participation_in_an_effect_of_christs_priesthood_implies_character_only_under_an_unrestricted_converse:
  fixes affordsParticipation imprints :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. affordsParticipation r"
    "\<forall> r. affordsParticipation r \<longrightarrow> imprints r"
  shows "\<forall> r. imprints r"
  using assms by blast

lemma a_penance_that_restores_the_prior_state_distinguishes_receiving_a_priestly_effect_from_being_deputed_anew:
  fixes penance :: "'r"
    and providesEffect appoints imprints :: "'r \<Rightarrow> bool"
  assumes "providesEffect penance"
    "\<not> appoints penance"
    "\<forall> r. imprints r \<longrightarrow> appoints r"
  shows "(providesEffect penance \<and> \<not> imprints penance) \<and> \<not> (\<forall> r. providesEffect r \<longrightarrow> imprints r)"
  using assms by blast

lemma a_single_sense_of_consecration_would_extend_character_to_every_rite_that_sanctifies:
  fixes sanctifies consecrates imprints :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. sanctifies r"
    "\<forall> r. sanctifies r \<longrightarrow> consecrates r"
    "\<forall> r. consecrates r \<longrightarrow> imprints r"
  shows "\<forall> r. imprints r"
  using assms by blast

lemma the_prologues_distinction_of_principal_and_secondary_effects_excludes_a_character_from_every_reception_of_grace:
  fixes baptism confirmation orders penance :: "'r"
    and deputes marks givesGrace :: "'r \<Rightarrow> bool"
  assumes "deputes baptism"
    "deputes confirmation"
    "deputes orders"
    "\<forall> r. deputes r \<longrightarrow> marks r"
    "givesGrace penance"
    "\<not> marks penance"
  shows "(marks baptism \<and> marks confirmation \<and> marks orders) \<and> \<not> (\<forall> r. givesGrace r \<longrightarrow> marks r)"
  by (rule a_sacrament_can_have_grace_as_its_principal_effect_without_imprinting_a_character[where baptism=baptism and confirmation=confirmation and orders=orders and penance=penance and deputes=deputes and marks=marks and givesGrace=givesGrace, OF assms(1-6)])

lemma an_intermediate_reality_in_each_rite_would_establish_character_everywhere_if_every_intermediate_were_a_character:
  fixes middle bearsCharacter :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<forall> r. \<exists> e. middle r e"
    "\<forall> r e. middle r e \<longrightarrow> bearsCharacter r e"
  shows "\<forall> r. \<exists> e. bearsCharacter r e"
  using assms by blast

lemma calling_character_both_reality_and_sign_does_not_make_every_such_intermediate_a_character:
  fixes species body unity :: "'e"
    and pointsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and isCharacter :: "'e \<Rightarrow> bool"
  assumes "pointsTo species body"
    "pointsTo body unity"
    "\<not> isCharacter body"
  shows "(\<exists> r. pointsTo species r \<and> pointsTo r unity) \<and> \<not> (\<forall> r. pointsTo species r \<longrightarrow> pointsTo r unity \<longrightarrow> isCharacter r)"
proof -
  have middle: "\<exists> r. pointsTo species r \<and> pointsTo r unity" by (rule the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity[where species=species and body=body and unity=unity and pointsTo=pointsTo, OF assms(1,2)])
  from middle assms show ?thesis by blast
qed

lemma the_repeatability_of_penance_provides_a_counterexample_to_universal_character:
  fixes penance :: "'r"
    and repeats character :: "'r \<Rightarrow> bool"
  assumes "repeats penance"
    "\<forall> r. character r \<longrightarrow> \<not> repeats r"
  shows "\<not> character penance \<and> \<not> (\<forall> r. character r)"
  using assms by blast

end
