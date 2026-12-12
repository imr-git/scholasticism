theory Aquinas_TheHeardWordTheOccasionOfPassionAndTheDirectionOfConsent
  imports Aquinas_TheGiftOfFaithAndThePresentationOfWhatIsToBeBelieved
begin

lemma the_preachers_burning_of_a_vice_can_refer_to_a_change_produced_through_a_word_heard_by_a_willing_listener:
  fixes preacher hearer :: "'agent"
    and preaches hears chooses :: "'agent \<Rightarrow> bool"
    and kindles :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "preaches preacher \<and> hears hearer"
    "chooses hearer"
    "\<forall> a b. preaches a \<longrightarrow> hears b \<longrightarrow> chooses b \<longrightarrow> kindles a b"
    "preacher \<noteq> hearer"
  shows "(kindles preacher hearer \<and> chooses hearer) \<and> (\<exists> a b. a \<noteq> b \<and> kindles a b \<and> chooses b)"
  using assms by blast

lemma denying_the_introduction_of_a_thought_and_affirming_both_introduction_and_incitement_diverge_on_the_same_agent:
  fixes devil :: "'agent"
    and introduces incites :: "'agent \<Rightarrow> bool"
  assumes "incites devil"
  shows "((\<not> introduces devil \<and> incites devil) \<longrightarrow> \<not> (introduces devil \<and> incites devil)) \<and> ((introduces devil \<and> incites devil) \<longrightarrow> \<not> (\<not> introduces devil \<and> incites devil)) \<and> incites devil"
  using assms by blast

lemma inferring_a_disposition_from_repeated_looks_can_supply_an_occasion_for_temptation_without_authorship_of_the_thought:
  fixes tempter person :: "'agent"
    and object :: "'object"
    and looks inclined :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
    and estimates prompts :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and accepts :: "'agent \<Rightarrow> bool"
  assumes "looks person object"
    "\<forall> a target. looks a target \<longrightarrow> estimates tempter a"
    "\<forall> a target. estimates tempter a \<longrightarrow> inclined a target \<longrightarrow> prompts tempter a"
    "inclined person object"
    "\<not> accepts person"
  shows "(estimates tempter person \<and> prompts tempter person \<and> \<not> accepts person) \<and> \<not> (\<forall> a. prompts tempter a \<longrightarrow> accepts a)"
  using assms by blast

lemma the_dependence_of_present_understanding_on_an_image_does_not_make_every_deliberate_choice_depend_on_the_present_passion:
  fixes refusal :: "'act"
    and understands usesImage chooses follows :: "'act \<Rightarrow> bool"
  assumes "\<forall> x. understands x \<longrightarrow> usesImage x"
    "chooses refusal \<and> \<not> follows refusal"
  shows "(\<forall> x. understands x \<longrightarrow> usesImage x) \<and> \<not> (\<forall> x. chooses x \<longrightarrow> follows x)"
  using assms by blast

lemma the_turning_of_a_kings_heart_is_assigned_to_god_while_a_counsellor_can_present_the_king_with_an_object_of_choice:
  fixes god counsellor king :: "'agent"
    and directs advises :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "directs god king"
    "\<forall> a k. directs a k \<longrightarrow> a = god"
    "advises counsellor king"
    "counsellor \<noteq> god"
  shows "(directs god king \<and> advises counsellor king \<and> \<not> directs counsellor king) \<and> \<not> (\<forall> a k. advises a k \<longrightarrow> directs a k)"
  using assms by metis

lemma giving_the_power_of_rational_appetite_and_presenting_a_good_to_it_are_distinct_grounds_for_attributing_a_movement_of_will:
  fixes god angel :: "'being"
    and offers inward givesWill effective :: "'being \<Rightarrow> bool"
  assumes "offers angel"
    "\<forall> a. inward a \<longrightarrow> givesWill a"
    "\<forall> a. givesWill a \<longrightarrow> a = god"
    "angel \<noteq> god"
    "effective god \<and> givesWill god"
  shows "(offers angel \<and> \<not> inward angel) \<and> (effective god \<and> givesWill god) \<and> \<not> (\<forall> a. offers a \<longrightarrow> inward a)"
  using the_angel_who_proposes_a_created_good_does_not_thereby_confer_the_rational_appetite_or_change_its_intrinsic_inclination[where angel=angel and god=god and presents=offers and inward=inward and givesWill=givesWill, OF assms(1-4)] assms(5) by blast

lemma the_same_excitation_of_anger_can_precede_consent_in_one_course_and_resistance_in_another:
  fixes yields withstands :: "'course"
    and anger resists follows :: "'course \<Rightarrow> bool"
  assumes "anger yields \<and> anger withstands"
    "follows yields"
    "resists withstands"
    "\<forall> c. resists c \<longrightarrow> \<not> follows c"
  shows "(anger withstands \<and> \<not> follows withstands) \<and> yields \<noteq> withstands \<and> (\<not> (\<forall> c. anger c \<longrightarrow> follows c)) \<and> \<not> (\<forall> c. anger c \<longrightarrow> \<not> follows c)"
  using a_stirred_passion_can_be_resisted_by_the_human_will[where impulse=withstands and stirred=anger and resists=resists and obeys=follows] assms by metis

lemma different_ministers_can_both_be_said_to_inflame_by_persuasion_without_either_determining_the_listeners_consent:
  fixes preacher angel :: "'agent"
    and persuades kindles determines :: "'agent \<Rightarrow> bool"
  assumes "persuades preacher \<and> persuades angel"
    "\<forall> a. persuades a \<longrightarrow> kindles a"
    "\<not> determines preacher \<and> \<not> determines angel"
  shows "(kindles preacher \<and> \<not> determines preacher) \<and> (kindles angel \<and> \<not> determines angel) \<and> \<not> (\<forall> a. kindles a \<longrightarrow> determines a)"
  using assms by blast

lemma an_inner_experience_of_prompting_does_not_establish_that_the_prompter_determines_the_use_of_the_cogitative_power:
  fixes temptation counsel :: "'occasion"
    and prompted experienced pursues good mediated divineSource :: "'occasion \<Rightarrow> bool"
  assumes "prompted temptation \<and> \<not> pursues temptation"
    "\<forall> x. prompted x \<longrightarrow> experienced x"
    "good counsel \<and> mediated counsel"
    "\<forall> x. good x \<longrightarrow> divineSource x"
  shows "(experienced temptation \<and> \<not> pursues temptation) \<and> (mediated counsel \<and> divineSource counsel) \<and> \<not> (\<forall> x. experienced x \<longrightarrow> pursues x)"
  using assms by blast

lemma a_judgment_using_a_phantasm_can_issue_in_the_choice_to_resist_the_passion_present_on_that_occasion:
  fixes restraint :: "'act"
    and deliberates image feels resists follows :: "'act \<Rightarrow> bool"
  assumes "deliberates restraint"
    "\<forall> x. deliberates x \<longrightarrow> image x"
    "feels restraint \<and> resists restraint"
    "\<forall> x. resists x \<longrightarrow> \<not> follows x"
  shows "(image restraint \<and> feels restraint \<and> \<not> follows restraint) \<and> \<not> (\<forall> x. deliberates x \<longrightarrow> feels x \<longrightarrow> follows x)"
  using assms by blast

end
