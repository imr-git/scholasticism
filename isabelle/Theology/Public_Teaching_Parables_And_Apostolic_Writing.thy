theory Public_Teaching_Parables_And_Apostolic_Writing
  imports Moral_New_Law The_Order_Of_Proclamation_And_The_Ground_Of_Offense
begin

lemma the_private_location_of_a_discourse_does_not_establish_a_permanent_intention_to_hide_it:
  fixes supper :: "'e"
    and teaching wholeCrowd :: "'e \<Rightarrow> bool"
  assumes "teaching supper \<and> \<not> wholeCrowd supper"
  shows "\<not> (\<forall> e. teaching e \<longrightarrow> wholeCrowd e)"
  using assms by blast

lemma the_same_teaching_can_be_restricted_in_its_first_geographical_range_and_open_in_its_final_commission:
  fixes disciple foreignHearer :: "'p"
    and initiallyHears laterHears :: "'p \<Rightarrow> bool"
  assumes "initiallyHears disciple"
    "\<not> initiallyHears foreignHearer"
    "laterHears foreignHearer"
  shows "(\<exists> p. initiallyHears p) \<and> (\<exists> p. laterHears p \<and> \<not> initiallyHears p) \<and> \<not> (\<forall> p. laterHears p \<longrightarrow> initiallyHears p)"
  using assms by blast

lemma a_restriction_on_deep_instruction_requires_a_distinction_between_audibility_and_understanding:
  fixes hearer :: "'p"
    and ready understands :: "'p \<Rightarrow> bool"
  assumes "\<not> ready hearer"
    "\<forall> p. understands p \<longrightarrow> ready p"
  shows "\<not> understands hearer"
  using assms by blast

lemma johns_saying_about_what_the_disciples_cannot_yet_bear_limits_the_material_shared_independently_of_the_audibility_of_what_is_given:
  fixes offered reserved :: "'c"
    and spoken understood :: "'c \<Rightarrow> bool"
  assumes "spoken offered \<and> \<not> understood offered"
    "\<not> spoken reserved"
  shows "((\<exists> c. spoken c \<and> \<not> understood c) \<and> \<not> (\<forall> c. spoken c)) \<and> offered \<noteq> reserved"
  using assms by auto

lemma equating_parable_with_silence_requires_treating_partial_communication_as_no_disclosure:
  fixes parable :: "'c"
    and figurative heardTeaching :: "'c \<Rightarrow> bool"
  assumes "figurative parable"
    "\<forall> c. figurative c \<longrightarrow> \<not> heardTeaching c"
  shows "\<not> heardTeaching parable"
  using assms by blast

lemma a_discourse_containing_a_parable_can_still_include_a_plain_statement:
  fixes discourse :: "'d"
    and figure plain :: "'s"
    and occurs :: "'s \<Rightarrow> 'd \<Rightarrow> bool"
    and figurative :: "'s \<Rightarrow> bool"
  assumes "occurs figure discourse \<and> occurs plain discourse"
    "figurative figure \<and> \<not> figurative plain"
  shows "(\<exists> s. occurs s discourse \<and> figurative s) \<and> \<not> (\<forall> s. occurs s discourse \<longrightarrow> figurative s)"
  using assms by blast

lemma johns_public_teaching_witness_denies_a_secret_intent_without_requiring_every_hearer_to_know_every_mystery:
  fixes instruction :: "'d"
    and openlyOffered intendedSecret :: "'d \<Rightarrow> bool"
  assumes "openlyOffered instruction \<and> \<not> intendedSecret instruction"
  shows "\<exists> d. openlyOffered d \<and> \<not> intendedSecret d"
  using assms by blast

lemma an_everlasting_word_requires_the_teachers_own_writing_only_if_its_transmission_depends_on_an_autograph:
  fixes doctrine :: "'c"
    and endures autograph :: "'c \<Rightarrow> bool"
  assumes "endures doctrine"
    "\<forall> c. endures c \<longrightarrow> autograph c"
  shows "autograph doctrine"
  using assms by blast

lemma the_disciples_can_write_what_the_head_commands_without_personal_handwriting_by_christ:
  fixes christ disciple reader :: "'p"
    and teaches writesFor commissions attributable :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "teaches christ disciple"
    "writesFor disciple reader"
    "commissions christ disciple"
    "\<forall> p d r. commissions p d \<longrightarrow> writesFor d r \<longrightarrow> attributable p r"
  shows "(\<exists> d. teaches christ d \<and> writesFor d reader) \<and> attributable christ reader"
proof -
  have route: "\<exists> d. teaches christ d \<and> writesFor d reader" by (rule a_teacher_can_reach_later_readers_through_the_writing_of_disciples[where christ=christ and disciple=disciple and reader=reader and teaches=teaches and writesFor=writesFor, OF assms(1,2)])
  from route assms(2-4) show ?thesis by blast
qed

lemma the_written_tablets_would_require_a_new_autograph_only_if_fulfillment_preserved_every_feature_of_the_figure:
  fixes old newLaw :: "'l"
    and outwardlyWritten :: "'l \<Rightarrow> bool"
    and figures :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "outwardlyWritten old"
    "figures old newLaw"
    "\<forall> x y. figures x y \<longrightarrow> outwardlyWritten x \<longrightarrow> outwardlyWritten y"
  shows "outwardlyWritten newLaw"
  using assms by blast

lemma the_new_laws_principal_inward_inscription_leaves_a_secondary_office_for_written_teaching:
  fixes grace writing :: "'e"
    and givesLife prepares principal secondary inscribedOnHeart :: "'e \<Rightarrow> bool"
  assumes "givesLife grace"
    "prepares writing"
    "\<forall> e. givesLife e \<longrightarrow> principal e"
    "\<forall> e. prepares e \<longrightarrow> secondary e"
    "inscribedOnHeart grace"
  shows "(principal grace \<and> secondary writing) \<and> inscribedOnHeart grace"
proof -
  have orderOfLaw: "principal grace \<and> secondary writing" by (rule the_principal_element_of_the_new_law_is_inward[where grace=grace and teaching=writing and confersLife=givesLife and preparesUse=prepares and principal=principal and secondary=secondary, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma preferring_the_teachers_own_writing_is_epistemically_decisive_only_if_the_objectors_would_accept_it:
  fixes critic :: "'p"
    and acceptsAutograph acceptsWitness persuaded :: "'p \<Rightarrow> bool"
  assumes "acceptsAutograph critic \<and> \<not> acceptsWitness critic"
    "\<forall> p. acceptsAutograph p \<longrightarrow> persuaded p"
  shows "persuaded critic \<and> \<not> acceptsWitness critic"
  using assms by blast

lemma suspicion_of_the_teacher_himself_undermines_the_claim_that_an_autograph_would_necessarily_secure_assent:
  fixes critic :: "'p"
    and distrustsTeacher receivesAutograph persuaded :: "'p \<Rightarrow> bool"
  assumes "distrustsTeacher critic"
    "receivesAutograph critic"
    "\<forall> p. distrustsTeacher p \<longrightarrow> \<not> persuaded p"
  shows "\<not> (\<forall> p. receivesAutograph p \<longrightarrow> persuaded p)"
  using assms by blast

lemma the_absence_of_an_autograph_in_the_canon_excludes_a_canonical_counterexample_to_the_articles_bibliographical_claim:
  fixes canonical pennedByChrist :: "'b \<Rightarrow> bool"
  assumes "\<forall> b. canonical b \<longrightarrow> \<not> pennedByChrist b"
  shows "\<not> (\<exists> b. canonical b \<and> pennedByChrist b)"
  using assms by blast

end
