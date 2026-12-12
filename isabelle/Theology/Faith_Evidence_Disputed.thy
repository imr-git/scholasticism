theory Faith_Evidence_Disputed
  imports Faith_Objects_Disputed
begin

lemma the_words_to_thomas_supply_a_case_of_seeing_and_believing:
  fixes sees believes :: "'a \<Rightarrow> bool"
    and thomas :: "'a"
  assumes "sees thomas"
    "believes thomas"
  shows "\<exists> a. sees a \<and> believes a"
  using assms by blast

lemma seeing_in_a_mirror_supplies_a_broader_use_of_vision:
  fixes throughMirror calledVision presentFaith :: "'a \<Rightarrow> bool"
    and cognition :: "'a"
  assumes "presentFaith cognition \<and> throughMirror cognition"
    "\<forall> x. throughMirror x \<longrightarrow> calledVision x"
  shows "presentFaith cognition \<and> calledVision cognition"
  using assms by blast

lemma light_suggests_a_power_to_see:
  fixes spiritualLight illuminates sees :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "spiritualLight faith"
    "\<forall> x. spiritualLight x \<longrightarrow> illuminates x"
    "\<forall> x. illuminates x \<longrightarrow> sees x"
  shows "sees faith"
  using assms by blast

lemma the_general_name_of_seeing_extends_to_hearing:
  fixes heard sensed seenBroadly :: "'a \<Rightarrow> bool"
    and proclamation :: "'a"
  assumes "heard proclamation"
    "\<forall> x. heard x \<longrightarrow> sensed x"
    "\<forall> x. sensed x \<longrightarrow> seenBroadly x"
  shows "seenBroadly proclamation"
  using assms by blast

lemma hebrews_attributes_faith_to_things_that_do_not_appear:
  fixes believed appears :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "\<forall> c. believed c \<longrightarrow> \<not> appears c"
    "appears p"
  shows "\<not> believed p"
  using assms by blast

lemma thomas_saw_humanity_and_confessed_divinity:
  fixes sees believes :: "'c \<Rightarrow> bool"
    and humanity divinity :: "'c"
  assumes "sees humanity"
    "believes divinity"
    "\<forall> x. sees x \<longrightarrow> \<not> believes x"
  shows "humanity \<noteq> divinity"
  using assms by metis

lemma evidence_of_credibility_differs_from_sight_of_content:
  fixes confirmedBySign evidentlyCredible directlySeen :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "confirmedBySign p"
    "\<forall> c. confirmedBySign c \<longrightarrow> evidentlyCredible c"
    "\<not> directlySeen p"
  shows "evidentlyCredible p \<and> \<not> directlySeen p"
  using assms by blast

lemma the_light_of_faith_disposes_assent:
  fixes fitsFaith disposedToAssent unsuitable :: "'c \<Rightarrow> bool"
    and p q :: "'c"
  assumes "fitsFaith p"
    "unsuitable q"
    "\<forall> c. fitsFaith c \<longrightarrow> disposedToAssent c"
    "\<forall> c. unsuitable c \<longrightarrow> \<not> disposedToAssent c"
  shows "disposedToAssent p \<and> \<not> disposedToAssent q"
  using assms by blast

lemma hearing_words_does_not_make_the_signified_thing_seen:
  fixes heard :: "'w \<Rightarrow> bool"
    and signifies :: "'w \<Rightarrow> 'o \<Rightarrow> bool"
    and seen :: "'o \<Rightarrow> bool"
    and w :: "'w"
    and obj :: "'o"
  assumes "heard w"
    "signifies w obj"
    "\<not> seen obj"
  shows "\<not> (\<forall> word thing. heard word \<longrightarrow> signifies word thing \<longrightarrow> seen thing)"
  using assms by blast

lemma the_objector_opposes_knowledge_to_ignorance:
  fixes known ignored :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "known p \<or> ignored p"
    "\<not> ignored p"
  shows "known p"
  using assms by blast

lemma the_use_of_reasons_suggests_scientific_knowledge:
  fixes argued demonstrated known :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "argued p"
    "\<forall> x. argued x \<longrightarrow> demonstrated x"
    "\<forall> x. demonstrated x \<longrightarrow> known x"
  shows "known p"
  using assms by blast

lemma a_demonstrated_preamble_can_be_numbered_among_beliefs:
  fixes proposed demonstrated known :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "proposed p"
    "demonstrated p"
    "\<forall> x. demonstrated x \<longrightarrow> known x"
  shows "\<exists> x. proposed x \<and> known x"
  using assms by blast

lemma the_argument_from_opinion_requires_a_comparability_premise:
  fixes canCoincideWithScience :: "'d \<Rightarrow> bool"
    and noFurther :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and faith opinion :: "'d"
  assumes "canCoincideWithScience opinion"
    "noFurther faith opinion"
    "\<forall> x y. noFurther x y \<longrightarrow> canCoincideWithScience y \<longrightarrow> canCoincideWithScience x"
  shows "canCoincideWithScience faith"
  using assms by blast

lemma gregory_distinguishes_manifest_recognition_from_faith:
  fixes known manifest believed :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "known p"
    "\<forall> x. known x \<longrightarrow> manifest x"
    "\<forall> x. manifest x \<longrightarrow> \<not> believed x"
  shows "\<not> believed p"
  using assms by blast

lemma knowledge_of_credibility_lies_between_ignorance_and_demonstration:
  fixes credible utterlyIgnored demonstrated :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "credible p"
    "\<forall> x. credible x \<longrightarrow> \<not> utterlyIgnored x"
    "\<not> demonstrated p"
  shows "\<not> utterlyIgnored p \<and> \<not> demonstrated p"
  using assms by blast

lemma revealed_premises_support_theological_deduction:
  fixes grants :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and entails :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and warranted :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and believer :: "'a"
    and scripture conclusion :: "'c"
  assumes "grants believer scripture"
    "entails scripture conclusion"
    "\<forall> a p q. grants a p \<longrightarrow> entails p q \<longrightarrow> warranted a q"
  shows "warranted believer conclusion"
  using assms by blast

lemma a_preamble_can_be_known_by_one_and_received_on_testimony_by_another:
  fixes possessesProof acceptsTestimony :: "'a \<Rightarrow> bool"
    and philosopher learner :: "'a"
  assumes "possessesProof philosopher"
    "acceptsTestimony learner \<and> \<not> possessesProof learner"
  shows "philosopher \<noteq> learner \<and> acceptsTestimony learner"
  using assms by metis

lemma distinct_propositions_about_one_thing_allow_science_and_faith:
  fixes topic :: "'c \<Rightarrow> 'o"
    and known believed :: "'c \<Rightarrow> bool"
    and p q :: "'c"
  assumes "topic p = topic q"
    "known p"
    "believed q"
    "\<forall> c. known c \<longrightarrow> \<not> believed c"
  shows "topic p = topic q \<and> p \<noteq> q"
  using assms by metis

lemma counting_every_scriptural_detail_would_challenge_a_fixed_list:
  fixes scriptural listed :: "'c \<Rightarrow> bool"
    and detail :: "'c"
  assumes "scriptural detail"
    "\<not> listed detail"
  shows "\<not> (\<forall> c. scriptural c \<longrightarrow> listed c)"
  using assms by blast

lemma one_formal_ground_does_not_divide_material_objects:
  fixes ground :: "'c \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and p q :: "'c"
  assumes "ground p = firstTruth"
    "ground q = firstTruth"
  shows "ground p = ground q"
  using assms by metis

lemma voluntary_belief_excludes_coercive_constraint:
  fixes believes willing compelled :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "believes a"
    "\<forall> x. believes x \<longrightarrow> willing x"
    "\<forall> x. compelled x \<longrightarrow> \<not> willing x"
  shows "\<not> compelled a"
  using assms by blast

lemma distinct_human_apprehensions_can_reach_one_divine_reality:
  fixes referent :: "'c \<Rightarrow> 'o"
    and p q :: "'c"
    and truth :: "'o"
  assumes "p \<noteq> q"
    "referent p = truth"
    "referent q = truth"
  shows "p \<noteq> q \<and> referent p = referent q"
  using assms by metis

lemma secondary_scriptural_matters_can_serve_primary_articles:
  fixes illustrates :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and primaryArticle secondary :: "'c \<Rightarrow> bool"
    and detail article :: "'c"
  assumes "illustrates detail article"
    "secondary detail"
    "\<forall> x. secondary x \<longrightarrow> \<not> primaryArticle x"
  shows "illustrates detail article \<and> \<not> primaryArticle detail"
  using assms by blast

lemma articles_can_differ_for_us_under_one_formal_authority:
  fixes ground :: "'c \<Rightarrow> 'g"
    and difficulty :: "'c \<Rightarrow> 'd"
    and p q :: "'c"
  assumes "ground p = ground q"
    "difficulty p \<noteq> difficulty q"
  shows "\<not> (\<forall> x y. ground x = ground y \<longrightarrow> difficulty x = difficulty y)"
  using assms by blast

lemma necessity_for_an_end_is_compatible_with_free_assent:
  fixes reachesEnd believes coerced :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "reachesEnd a"
    "\<forall> x. reachesEnd x \<longrightarrow> believes x"
    "\<not> coerced a"
  shows "believes a \<and> \<not> coerced a"
  using assms by blast

end
