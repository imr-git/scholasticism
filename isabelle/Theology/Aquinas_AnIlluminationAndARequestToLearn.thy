theory Aquinas_AnIlluminationAndARequestToLearn
  imports Aquinas_FromTheHiddenWordToVoluntaryAddress
begin

lemma the_glosss_example_of_a_superior_announcing_the_divine_will_does_not_identify_every_angelic_utterance_as_such_an_announcement:
  fixes divineReport request :: "'message"
    and speech illuminates :: "'message \<Rightarrow> bool"
  assumes "speech divineReport \<and> illuminates divineReport"
    "speech request \<and> \<not> illuminates request"
  shows "divineReport \<noteq> request \<and> (\<exists> m. speech m \<and> illuminates m) \<and> \<not> (\<forall> m. speech m \<longrightarrow> illuminates m)"
  using assms by metis

lemma a_feature_shared_by_illumination_and_speech_does_not_suffice_to_identify_their_extensions:
  fixes teaching asking :: "'act"
    and manifests firstTruth enlightens :: "'act \<Rightarrow> bool"
  assumes "manifests teaching \<and> manifests asking"
    "firstTruth teaching \<and> \<not> firstTruth asking"
    "\<forall> x. enlightens x \<longrightarrow> firstTruth x"
  shows "(manifests asking \<and> \<not> enlightens asking) \<and> \<not> (\<forall> x. manifests x \<longrightarrow> enlightens x)"
  using assms by blast

lemma gregorys_account_of_god_showing_the_angels_what_they_should_do_establishes_no_universal_rule_about_created_speakers:
  fixes god angel :: "'agent"
    and command appeal :: "'utterance"
    and speaks instructs :: "'agent \<Rightarrow> 'utterance \<Rightarrow> bool"
  assumes "speaks god command"
    "\<forall> w. speaks god w \<longrightarrow> instructs god w"
    "speaks angel appeal \<and> \<not> instructs angel appeal"
  shows "instructs god command \<and> god \<noteq> angel \<and> \<not> (\<forall> a w. speaks a w \<longrightarrow> instructs a w)"
  using assms by metis

lemma a_lower_angel_asking_the_identity_of_the_king_of_glory_speaks_upward_without_teaching_the_answer:
  fixes pupil teacher :: "'angel"
    and identity :: "'truth"
    and asks speaks instructs :: "'angel \<Rightarrow> 'angel \<Rightarrow> 'truth \<Rightarrow> bool"
    and knows :: "'angel \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "asks pupil teacher identity"
    "\<forall> a b t. asks a b t \<longrightarrow> speaks a b t"
    "\<not> knows pupil identity"
    "\<forall> a b t. instructs a b t \<longrightarrow> knows a t"
  shows "speaks pupil teacher identity \<and> \<not> instructs pupil teacher identity \<and> \<not> (\<forall> a b t. speaks a b t \<longrightarrow> instructs a b t)"
  using assms by blast

lemma a_lower_speaker_is_first_concerning_its_own_intention_without_becoming_superior_in_the_order_of_intelligible_truth:
  fixes lower higher :: "'angel"
    and intention :: "'content"
    and discloses speaks enlightens :: "'angel \<Rightarrow> 'angel \<Rightarrow> 'content \<Rightarrow> bool"
    and below :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "below lower higher"
    "discloses lower higher intention"
    "\<forall> a b c. discloses a b c \<longrightarrow> speaks a b c"
    "\<forall> a b c. below a b \<longrightarrow> \<not> enlightens a b c"
  shows "(speaks lower higher intention \<and> \<not> enlightens lower higher intention) \<and> \<not> (\<forall> a b c. speaks a b c \<longrightarrow> enlightens a b c)"
  using a_lower_angel_can_disclose_its_will_to_a_superior[where lower=lower and higher=higher and intention=intention and freelyDiscloses=discloses and speaks=speaks and illuminates=enlightens and below=below, OF assms] by blast

lemma the_truth_that_man_is_an_animal_and_the_disclosure_that_i_wish_to_learn_have_different_explanatory_grounds:
  fixes truth request :: "'content"
    and groundedInThing groundedInChoice trueReport :: "'content \<Rightarrow> bool"
  assumes "groundedInThing truth \<and> trueReport truth"
    "groundedInChoice request \<and> trueReport request"
    "\<not> groundedInThing request"
  shows "(trueReport truth \<and> trueReport request) \<and> truth \<noteq> request \<and> \<not> (\<forall> t. trueReport t \<longrightarrow> groundedInThing t)"
  using assms by metis

lemma cajetans_example_of_michael_and_martin_keeps_the_proposition_fixed_while_changing_the_ground_on_which_it_is_announced:
  fixes divine personal :: "'report"
    and meaning :: "'report \<Rightarrow> 'content"
    and firstRule revealsWish informative strengthens :: "'report \<Rightarrow> bool"
  assumes "meaning divine = meaning personal"
    "firstRule divine \<and> \<not> firstRule personal"
    "revealsWish personal"
    "\<forall> r. revealsWish r \<longrightarrow> informative r"
    "\<not> strengthens personal"
  shows "(meaning divine = meaning personal \<and> divine \<noteq> personal) \<and> (informative personal \<and> \<not> strengthens personal) \<and> \<not> (\<forall> a b. meaning a = meaning b \<longrightarrow> (firstRule a \<longleftrightarrow> firstRule b))"
  using assms by metis

lemma the_same_private_request_answers_both_the_argument_from_the_gloss_and_the_argument_from_a_common_definition:
  fixes pupil teacher :: "'angel"
    and higher speaks enlightens :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "higher teacher pupil \<and> \<not> higher pupil teacher"
    "enlightens teacher pupil"
    "\<forall> a b. enlightens a b \<longrightarrow> speaks a b"
    "speaks pupil teacher \<and> \<not> enlightens pupil teacher"
  shows "speaks teacher pupil \<and> \<not> (\<forall> a b. speaks a b \<longrightarrow> higher a b) \<and> \<not> (\<forall> a b. speaks a b \<longrightarrow> enlightens a b)"
  using assms by blast

lemma the_authority_of_the_divine_will_to_settle_a_question_of_truth_does_not_pass_to_an_angel_by_the_fact_that_both_can_speak:
  fixes god angel :: "'agent"
    and speaking rulesTruth :: "'agent \<Rightarrow> bool"
  assumes "speaking god \<and> rulesTruth god"
    "speaking angel \<and> \<not> rulesTruth angel"
  shows "(speaking god \<and> speaking angel) \<and> god \<noteq> angel \<and> \<not> (\<forall> a. speaking a \<longrightarrow> rulesTruth a)"
  using assms by metis

end
