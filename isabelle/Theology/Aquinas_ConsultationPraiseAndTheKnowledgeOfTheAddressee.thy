theory Aquinas_ConsultationPraiseAndTheKnowledgeOfTheAddressee
  imports Aquinas_AnIlluminationAndARequestToLearn
begin

lemma the_omniscience_of_the_addressee_excludes_giving_him_new_information_about_even_the_speakers_private_purpose:
  fixes god :: "'being"
    and knows :: "'being \<Rightarrow> 'truth \<Rightarrow> bool"
    and informs :: "'being \<Rightarrow> 'being \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "\<forall> t. knows god t"
    "\<forall> a b t. informs a b t \<longrightarrow> \<not> knows b t"
  shows "(\<forall> a t. \<not> informs a god t) \<and> \<not> (\<exists> a t. informs a god t)"
  using assms by blast

lemma always_ordering_ones_praise_to_god_is_compatible_with_also_addressing_a_fellow_angel_on_a_particular_occasion:
  fixes encounter :: "'moment"
    and praises speaksToFellow :: "'moment \<Rightarrow> bool"
  assumes "\<forall> t. praises t"
    "speaksToFellow encounter"
  shows "(\<exists> t. praises t \<and> speaksToFellow t) \<and> \<not> (\<forall> t. praises t \<longrightarrow> \<not> speaksToFellow t)"
  using assms by blast

lemma the_angels_how_long_and_the_lords_words_of_comfort_form_an_exchange_without_the_angel_breaking_news_to_god:
  fixes angel lord interpreter :: "'being"
    and asks consoles addresses :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "asks angel lord"
    "consoles lord interpreter"
    "\<forall> a b. asks a b \<longrightarrow> addresses a b"
    "\<forall> a b. consoles a b \<longrightarrow> addresses a b"
  shows "(addresses angel lord \<and> addresses lord interpreter) \<and> (\<exists> a. asks a lord \<and> addresses a lord)"
  using assms by blast

lemma the_vocative_in_zechariah_identifies_the_addressee_even_where_the_variant_changes_the_grammatical_relation_of_the_angel_to_god:
  fixes received variant :: "'reading"
    and lord :: "'person"
    and recipient :: "'reading \<Rightarrow> 'person"
    and namesAffiliation :: "'reading \<Rightarrow> bool"
  assumes "recipient received = lord \<and> recipient variant = lord"
    "namesAffiliation received \<and> \<not> namesAffiliation variant"
  shows "recipient received = recipient variant \<and> received \<noteq> variant \<and> \<not> (\<forall> a b. recipient a = recipient b \<longrightarrow> (namesAffiliation a \<longleftrightarrow> namesAffiliation b))"
  using assms by metis

lemma a_request_for_divine_instruction_can_put_the_addressee_in_the_role_of_teacher_while_the_angel_is_the_one_who_speaks:
  fixes angel god :: "'being"
    and undertaking :: "'matter"
    and consults informs addresses :: "'being \<Rightarrow> 'being \<Rightarrow> 'matter \<Rightarrow> bool"
    and knows :: "'being \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes "consults angel god undertaking"
    "\<forall> a b t. consults a b t \<longrightarrow> addresses a b t"
    "knows god undertaking"
    "\<forall> a b t. informs a b t \<longrightarrow> \<not> knows b t"
  shows "(addresses angel god undertaking \<and> \<not> informs angel god undertaking) \<and> \<not> (\<forall> a b t. addresses a b t \<longrightarrow> informs a b t)"
  using address_to_god_can_seek_instruction_without_informing_him[where angel=angel and god=god and task=undertaking and consults=consults and informs=informs and addresses=addresses and alreadyKnows=knows, OF assms] by blast

lemma gregorys_angels_praising_the_lamb_express_admiration_of_excellence_that_they_do_not_exhaustively_comprehend:
  fixes praise :: "'act"
    and beholds admires comprehends audible addresses :: "'act \<Rightarrow> bool"
  assumes "beholds praise \<and> admires praise"
    "\<not> comprehends praise \<and> \<not> audible praise"
    "\<forall> a. beholds a \<longrightarrow> admires a \<longrightarrow> addresses a"
  shows "(addresses praise \<and> \<not> comprehends praise \<and> \<not> audible praise) \<and> \<not> (\<forall> a. addresses a \<longrightarrow> audible a)"
  using assms by blast

lemma the_question_which_obtains_an_answer_makes_the_unknown_known_to_its_speaker:
  fixes pupil teacher :: "'person"
    and before after :: "'time"
    and knows :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes "\<not> knows pupil before \<and> knows pupil after"
    "knows teacher before \<and> knows teacher after"
  shows "(knows pupil after \<and> knows teacher after) \<and> pupil \<noteq> teacher \<and> before \<noteq> after"
  using assms by metis

lemma continual_praise_and_a_consultation_occasioned_by_a_new_task_have_different_time_distributions:
  fixes earlier later :: "'time"
    and praises newTask consults :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. praises t"
    "\<not> newTask earlier \<and> newTask later"
    "\<forall> t. consults t \<longleftrightarrow> newTask t"
  shows "(praises earlier \<and> praises later) \<and> (\<not> consults earlier \<and> consults later) \<and> \<not> (\<forall> t. praises t \<longrightarrow> consults t)"
  using assms by blast

end
