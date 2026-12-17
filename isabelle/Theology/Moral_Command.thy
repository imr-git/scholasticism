theory Moral_Command
  imports Moral_Use
begin

lemma command_as_rational_motion:
  fixes command orders moves rational presupposesWill :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. command x \<longrightarrow> orders x \<and> moves x"
    "\<forall> x. orders x \<longrightarrow> rational x"
    "\<forall> x. moves x \<longrightarrow> presupposesWill x"
    "command a"
  shows "rational a \<and> presupposesWill a"
  using assms by blast

lemma a_brute_cannot_command:
  fixes beast commands orders rational :: "'p \<Rightarrow> bool"
    and b :: "'p"
  assumes "beast b"
    "\<forall> x. beast x \<longrightarrow> \<not> rational x"
    "\<forall> x. commands x \<longrightarrow> orders x"
    "\<forall> x. orders x \<longrightarrow> rational x"
  shows "\<not> commands b"
  using assms by blast

lemma command_precedes_executive_use:
  fixes before :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and command operation useAct :: "'a"
  assumes "before command operation"
    "operation = useAct"
    "\<forall> x. \<not> before x x"
  shows "before command useAct \<and> command \<noteq> useAct"
  using assms by metis

lemma command_and_execution_one_human_deed:
  fixes belongs :: "'part \<Rightarrow> 'whole"
    and formal material :: "'part \<Rightarrow> bool"
    and command execution :: "'part"
    and deed :: "'whole"
  assumes "formal command"
    "material execution"
    "\<forall> p. formal p \<longrightarrow> \<not> material p"
    "belongs command = deed"
    "belongs execution = deed"
  shows "belongs command = belongs execution \<and> command \<noteq> execution"
  using assms by metis

lemma an_act_of_willing_can_be_commanded:
  fixes willing judgedGood ordered commandable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "willing a"
    "judgedGood a"
    "\<forall> x. willing x \<longrightarrow> judgedGood x \<longrightarrow> ordered x"
    "\<forall> x. ordered x \<longrightarrow> commandable x"
  shows "\<exists> x. willing x \<and> commandable x"
  using assms by blast

lemma attention_and_necessary_assent:
  fixes directs maySuspend necessaryAssent :: "'a \<Rightarrow> bool"
    and attention assent :: "'a"
  assumes "directs attention"
    "necessaryAssent assent"
    "\<forall> x. necessaryAssent x \<longrightarrow> \<not> maySuspend x"
  shows "directs attention \<and> \<not> maySuspend assent"
  using assms by blast

lemma sensitive_appetite_partially_governable:
  fixes governed bodilyDisposition :: "'g \<Rightarrow> bool"
    and image body :: "'g"
  assumes "governed image"
    "bodilyDisposition body"
    "\<forall> x. bodilyDisposition x \<longrightarrow> \<not> governed x"
  shows "governed image \<and> \<not> governed body \<and> image \<noteq> body"
  using assms by metis

lemma vegetative_action_outside_command:
  fixes vegetative followsApprehension commandable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. vegetative x \<longrightarrow> \<not> followsApprehension x"
    "\<forall> x. commandable x \<longrightarrow> followsApprehension x"
    "vegetative a"
  shows "\<not> commandable a"
  using assms by blast

lemma limb_obedience_tracks_its_power:
  fixes faculty :: "'motion \<Rightarrow> 'power"
    and controllable :: "'power \<Rightarrow> bool"
    and commandable :: "'motion \<Rightarrow> bool"
    and sensitive natural :: "'power"
    and gesture pulse :: "'motion"
  assumes "\<forall> m. commandable m \<longleftrightarrow> controllable (faculty m)"
    "faculty gesture = sensitive"
    "faculty pulse = natural"
    "controllable sensitive"
    "\<not> controllable natural"
  shows "commandable gesture \<and> \<not> commandable pulse"
  using assms by metis

end
