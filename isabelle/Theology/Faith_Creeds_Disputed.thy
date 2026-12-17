theory Faith_Creeds_Disputed
  imports Faith_Articles_Disputed
begin

lemma a_new_creed_would_be_excluded_if_it_added_another_faith:
  fixes addsToRule forbidden :: "'c \<Rightarrow> bool"
    and creed :: "'c"
  assumes "addsToRule creed"
    "\<forall> c. addsToRule c \<longrightarrow> forbidden c"
  shows "forbidden creed"
  using assms by blast

lemma one_faith_gives_one_formula_only_if_expression_is_unique:
  fixes content :: "'f \<Rightarrow> 'c"
    and a b :: "'f"
  assumes "content a = content b"
    "\<forall> x y. content x = content y \<longrightarrow> x = y"
  shows "a = b"
  using assms by blast

lemma a_common_profession_can_exceed_an_individuals_formation:
  fixes professes hasCharity :: "'a \<Rightarrow> bool"
    and speaker :: "'a"
  assumes "professes speaker"
    "\<not> hasCharity speaker"
  shows "\<not> (\<forall> a. professes a \<longrightarrow> hasCharity a)"
  using assms by blast

lemma omission_of_a_known_article_challenges_exhaustive_restating:
  fixes article repeatedInFathers :: "'c \<Rightarrow> bool"
    and descent :: "'c"
  assumes "article descent"
    "\<not> repeatedInFathers descent"
  shows "\<not> (\<forall> c. article c \<longrightarrow> repeatedInFathers c)"
  using assms by blast

lemma the_church_cannot_be_the_ultimate_end_of_faith_as_a_creature:
  fixes ultimateTerm :: "'p \<Rightarrow> bool"
    and church god :: "'p"
  assumes "church \<noteq> god"
    "\<forall> x. ultimateTerm x \<longrightarrow> x = god"
  shows "\<not> ultimateTerm church"
  using assms by blast

lemma public_proposal_and_liturgical_singing_would_coincide_under_a_stronger_rule:
  fixes creed publiclyProposed sungAtMass :: "'c \<Rightarrow> bool"
    and c :: "'c"
  assumes "creed c"
    "\<forall> x. creed x \<longrightarrow> publiclyProposed x"
    "\<forall> x. publiclyProposed x \<longrightarrow> sungAtMass x"
  shows "sungAtMass c"
  using assms by blast

lemma the_spirits_guidance_grounds_the_counterargument_about_the_creed:
  fixes universallyIssued governedByTruth trustworthy :: "'c \<Rightarrow> bool"
    and creed :: "'c"
  assumes "universallyIssued creed"
    "\<forall> x. universallyIssued x \<longrightarrow> governedByTruth x"
    "\<forall> x. governedByTruth x \<longrightarrow> trustworthy x"
  shows "trustworthy creed"
  using assms by blast

lemma collection_for_busy_hearers_can_preserve_scriptural_content:
  fixes inCreed scriptural readilyOffered :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "inCreed p"
    "\<forall> c. inCreed c \<longrightarrow> scriptural c"
    "\<forall> c. inCreed c \<longrightarrow> readilyOffered c"
  shows "readilyOffered p \<and> \<not> (\<exists> c. inCreed c \<and> \<not> scriptural c)"
  using assms by blast

lemma explicitness_can_differ_without_different_faith:
  fixes implicitInFirst explicitInFirst explicitInSecond :: "'c \<Rightarrow> bool"
    and p :: "'c"
  assumes "implicitInFirst p"
    "\<not> explicitInFirst p"
    "explicitInSecond p"
  shows "implicitInFirst p \<and> \<not> (\<forall> c. explicitInSecond c \<longrightarrow> explicitInFirst c)"
  using assms by blast

lemma the_public_profession_speaks_in_the_voice_of_the_church:
  fixes speaksForChurch expressesFormedFaith personallyFormed :: "'a \<Rightarrow> bool"
    and speaker :: "'a"
  assumes "speaksForChurch speaker"
    "\<forall> x. speaksForChurch x \<longrightarrow> expressesFormedFaith x"
    "\<not> personallyFormed speaker"
  shows "expressesFormedFaith speaker \<and> \<not> personallyFormed speaker"
  using assms by blast

lemma a_later_symbol_can_presuppose_an_earlier_article:
  fixes earlierSettled retained repeated :: "'c \<Rightarrow> bool"
    and descent :: "'c"
  assumes "earlierSettled descent"
    "\<forall> c. earlierSettled c \<longrightarrow> retained c"
    "\<not> repeated descent"
  shows "retained descent \<and> \<not> repeated descent"
  using assms by blast

lemma a_reference_to_the_church_can_terminate_in_the_sanctifying_spirit:
  fixes sanctifies :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and termOfTrust :: "'p \<Rightarrow> bool"
    and spirit church :: "'p"
  assumes "sanctifies spirit church"
    "\<forall> x. sanctifies x church \<longrightarrow> termOfTrust x"
  shows "sanctifies spirit church \<and> termOfTrust spirit"
  using assms by blast

lemma different_settings_account_for_different_public_uses:
  fixes explanatory publicPeace sungPublicly :: "'c \<Rightarrow> bool"
    and fathers :: "'c"
  assumes "explanatory fathers"
    "publicPeace fathers"
    "\<forall> c. explanatory c \<longrightarrow> publicPeace c \<longrightarrow> sungPublicly c"
  shows "sungPublicly fathers"
  using assms by blast

lemma cessation_of_an_earlier_cause_does_not_alone_exclude_later_exposition:
  fixes priorCause furtherExposition :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "\<not> priorCause now"
    "\<forall> t. furtherExposition t \<longrightarrow> priorCause t"
  shows "\<not> furtherExposition now"
  using assms by blast

lemma a_universal_prohibition_would_exclude_private_power_to_publish:
  fixes prohibited permitted :: "'a \<Rightarrow> bool"
    and newEdition :: "'a"
  assumes "prohibited newEdition"
    "\<forall> a. prohibited a \<longrightarrow> \<not> permitted a"
  shows "\<not> permitted newEdition"
  using assms by blast

lemma athanasiuss_text_challenges_exclusive_authority_if_compilation_equals_definition:
  fixes composed promulgates pontiff :: "'a \<Rightarrow> bool"
    and athanasius :: "'a"
  assumes "composed athanasius"
    "\<not> pontiff athanasius"
    "\<forall> a. composed a \<longrightarrow> promulgates a"
  shows "\<not> (\<forall> a. promulgates a \<longrightarrow> pontiff a)"
  using assms by blast

lemma an_authorized_general_council_connects_the_creed_to_papal_authority:
  fixes issues :: "'c \<Rightarrow> bool"
    and summonedBy :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
    and authorizes :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and council :: "'c"
    and pontiff :: "'p"
  assumes "issues council"
    "summonedBy council pontiff"
    "\<forall> c p. issues c \<longrightarrow> summonedBy c p \<longrightarrow> authorizes p c"
  shows "authorizes pontiff council"
  using assms by blast

lemma apostolic_sufficiency_can_coexist_with_later_need_for_clarification:
  fixes sufficientDeposit distorted needsClarification :: "'c \<Rightarrow> bool"
    and doctrine :: "'c"
  assumes "sufficientDeposit doctrine"
    "distorted doctrine"
    "\<forall> c. distorted c \<longrightarrow> needsClarification c"
  shows "sufficientDeposit doctrine \<and> needsClarification doctrine"
  using assms by blast

lemma a_prohibition_of_another_faith_differs_from_explaining_the_same_faith:
  fixes maintainsFaith substitutesFaith prohibitedAsDifferentFaith :: "'a \<Rightarrow> bool"
    and exposition :: "'a"
  assumes "maintainsFaith exposition"
    "\<forall> a. maintainsFaith a \<longrightarrow> \<not> substitutesFaith a"
    "\<forall> a. prohibitedAsDifferentFaith a \<longrightarrow> substitutesFaith a"
  shows "\<not> prohibitedAsDifferentFaith exposition"
  using assms by blast

lemma teaching_and_its_authoritative_reception_are_distinct_acts:
  fixes composed receives :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and acceptedRule :: "'c \<Rightarrow> bool"
    and author pontiff :: "'a"
    and textOfFaith :: "'c"
  assumes "composed author textOfFaith"
    "receives pontiff textOfFaith"
    "\<forall> c. receives pontiff c \<longrightarrow> acceptedRule c"
  shows "composed author textOfFaith \<and> acceptedRule textOfFaith"
  using assms by blast

end
