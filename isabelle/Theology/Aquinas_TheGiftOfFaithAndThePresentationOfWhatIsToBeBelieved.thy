theory Aquinas_TheGiftOfFaithAndThePresentationOfWhatIsToBeBelieved
  imports Aquinas_VisibleWondersTheStoneAndTheScopeOfCreatedPower
begin

lemma the_divine_gift_in_baptism_does_not_assign_the_infusing_of_faith_to_everyone_who_helps_to_make_a_truth_known:
  fixes god teacher pupil :: "'agent"
    and article :: "'truth"
    and teaches :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and grants :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and knows :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "teaches teacher pupil article"
    "\<forall> a b t. teaches a b t \<longrightarrow> knows b t"
    "\<forall> a p. grants a p \<longrightarrow> a = god"
    "teacher \<noteq> god"
    "grants god pupil"
  shows "(grants god pupil \<and> knows pupil article \<and> \<not> grants teacher pupil) \<and> \<not> (\<forall> a b t. teaches a b t \<longrightarrow> grants a b)"
  using strengthening_a_received_light_and_showing_a_truth_that_concerns_grace_do_not_confer_grace_on_the_learner[where god=god and teacher=teacher and pupil=pupil and aboutGrace=article and teaches=teaches and grantsLight=grants and knows=knows, OF assms(1-4)] assms(5) by blast

lemma a_visible_work_can_disclose_an_invisible_maker_without_picturing_that_maker_or_identifying_the_one_who_assists_the_inference:
  fixes work maker :: "'object"
    and image :: "'image"
    and helper :: "'agent"
    and depicts :: "'image \<Rightarrow> 'object \<Rightarrow> bool"
    and fromEffect :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and supports :: "'image \<Rightarrow> 'object \<Rightarrow> bool"
    and canAid :: "'agent \<Rightarrow> 'image \<Rightarrow> bool"
  assumes "depicts image work"
    "fromEffect work maker"
    "\<forall> i e c. depicts i e \<longrightarrow> fromEffect e c \<longrightarrow> supports i c"
    "\<forall> i. \<not> depicts i maker"
    "canAid helper image"
  shows "(supports image maker \<and> \<not> depicts image maker \<and> canAid helper image) \<and> \<not> (\<forall> i x. supports i x \<longrightarrow> depicts i x)"
  using an_image_of_a_sensible_effect_can_support_thinking_of_its_cause_without_picturing_the_cause[where effect=work and cause=maker and image=image and depicts=depicts and fromEffect=fromEffect and supports=supports, OF assms(1-4)] assms(5) by blast

lemma ignorance_of_a_teacher_would_exclude_illumination_only_if_every_learner_could_identify_the_agent:
  fixes pupil teacher :: "'person"
    and claim :: "'truth"
    and sees :: "'person \<Rightarrow> 'truth \<Rightarrow> bool"
    and assisted knowsSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sees pupil claim"
    "assisted pupil teacher"
    "\<not> knowsSource pupil teacher"
  shows "(sees pupil claim \<and> assisted pupil teacher) \<and> \<not> (\<forall> p a. assisted p a \<longrightarrow> knowsSource p a)"
  using assms by blast

lemma the_law_mediated_by_angels_supplies_an_instance_of_human_illumination_when_the_instruction_manifests_a_divine_truth:
  fixes messenger hearer :: "'agent"
    and law :: "'truth"
    and discloses enlightens :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and practical :: "'truth \<Rightarrow> bool"
  assumes "discloses messenger hearer law"
    "practical law"
    "\<forall> a b t. discloses a b t \<longrightarrow> enlightens a b t"
  shows "(enlightens messenger hearer law \<and> practical law) \<and> (\<exists> a b t. practical t \<and> enlightens a b t)"
  using assms by blast

lemma the_capacity_needed_for_an_intelligible_lesson_can_be_strengthened_while_its_content_is_given_to_a_human_under_a_sensible_likeness:
  fixes teacher pupil :: "'agent"
    and lesson :: "'truth"
    and turns strengthens :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and adapts :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and suited receives :: "'truth \<Rightarrow> 'agent \<Rightarrow> bool"
    and knows :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and inLikeness :: "'truth \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "turns teacher pupil"
    "\<forall> a b. turns a b \<longrightarrow> strengthens a b"
    "adapts teacher lesson"
    "\<forall> t. adapts teacher t \<longrightarrow> suited t pupil"
    "receives lesson pupil"
    "\<forall> t p. suited t p \<longrightarrow> receives t p \<longrightarrow> knows p t"
    "\<forall> t. suited t pupil \<longrightarrow> inLikeness t pupil"
  shows "(strengthens teacher pupil \<and> knows pupil lesson) \<and> inLikeness lesson pupil"
  using a_higher_teacher_can_adapt_the_account_for_a_lesser_intellect_while_the_recipient_gains_power_to_understand_it[where teacher=teacher and pupil=pupil and lesson=lesson and turns=turns and strengthens=strengthens and divides=adapts and suited=suited and receives=receives and understands=knows, OF assms(1-6)] assms(3,4,7) by blast

lemma being_brought_to_the_altar_without_consent_and_believing_what_one_hears_have_distinct_voluntary_conditions:
  fixes hearer :: "'person"
    and present presented willing believes :: "'person \<Rightarrow> bool"
  assumes "present hearer \<and> presented hearer"
    "\<not> willing hearer"
    "\<forall> p. believes p \<longrightarrow> willing p"
  shows "(present hearer \<and> presented hearer \<and> \<not> believes hearer) \<and> \<not> (\<forall> p. present p \<longrightarrow> presented p \<longrightarrow> believes p)"
  using assms by blast

lemma the_divine_source_of_the_believers_habit_is_compatible_with_an_angel_revealing_and_a_preacher_conveying_the_same_article:
  fixes god angel preacher hearer :: "'agent"
    and creed task :: "'truth"
    and infuses :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and reveals preaches presents :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and article :: "'truth \<Rightarrow> bool"
  assumes "infuses god hearer"
    "\<forall> a p. infuses a p \<longrightarrow> a = god"
    "angel \<noteq> god \<and> preacher \<noteq> god"
    "reveals angel creed \<and> preaches preacher creed"
    "\<forall> a t. (reveals a t \<or> preaches a t) \<longrightarrow> presents a t"
    "reveals angel task \<and> \<not> article task"
  shows "(presents angel creed \<and> presents preacher creed) \<and> (\<not> infuses angel hearer \<and> \<not> infuses preacher hearer) \<and> (\<exists> t. presents angel t \<and> \<not> article t) \<and> infuses god hearer"
  using assms by blast

lemma a_strengthened_intellect_can_find_a_further_truth_in_the_same_evidence_without_receiving_a_new_creature_as_its_object:
  fixes before after :: "'stage"
    and source :: "'stage \<Rightarrow> 'evidence"
    and reaches :: "'stage \<Rightarrow> 'truth \<Rightarrow> bool"
    and higher :: "'truth"
  assumes "source before = source after"
    "\<not> reaches before higher \<and> reaches after higher"
  shows "(source before = source after \<and> before \<noteq> after) \<and> \<not> (\<forall> a b. source a = source b \<longrightarrow> (\<forall> t. reaches a t \<longleftrightarrow> reaches b t))"
  using assms by metis

lemma recognizing_ones_present_act_of_thought_does_not_by_itself_identify_the_created_helper_or_define_intellect:
  fixes pupil :: "'subject"
    and thought :: "'act"
    and performs aware :: "'subject \<Rightarrow> 'act \<Rightarrow> bool"
    and recognizes definesNature knowsHelper :: "'subject \<Rightarrow> bool"
  assumes "performs pupil thought"
    "\<forall> x t. performs x t \<longrightarrow> aware x t"
    "\<forall> x t. performs x t \<longrightarrow> aware x t \<longrightarrow> recognizes x"
    "\<not> definesNature pupil"
    "\<not> knowsHelper pupil"
  shows "(recognizes pupil \<and> \<not> definesNature pupil \<and> \<not> knowsHelper pupil) \<and> \<not> (\<forall> x. recognizes x \<longrightarrow> knowsHelper x)"
  using socrates_can_recognize_that_he_thinks_while_still_having_to_inquire_into_the_nature_of_thought[where socrates=pupil and thought=thought and performs=performs and aware=aware and recognizesSelf=recognizes and definesMind=definesNature, OF assms(1-4)] assms(5) by blast

end
