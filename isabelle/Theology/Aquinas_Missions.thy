theory Aquinas_Missions
  imports Aquinas_PersonalPredication
begin

lemma identity_of_nature_excludes_inequality:
  fixes father son :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and unequal :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "nature father = nature son"
      "(\<forall> a b. unequal a b \<longrightarrow> nature a \<noteq> nature b)"
  shows "\<not> unequal father son"
  using assms by blast

lemma no_delay_in_eternal_generation:
  fixes fatherPresent sonPresent unready successive :: "'t \<Rightarrow> bool"
  assumes "(\<forall> t. fatherPresent t \<longrightarrow> \<not> sonPresent t \<longrightarrow> unready t \<or> successive t)"
      "(\<forall> t. \<not> unready t)"
      "(\<forall> t. \<not> successive t)"
  shows "(\<forall> t. fatherPresent t \<longrightarrow> sonPresent t)"
  using assms by blast

lemma an_order_of_origin_without_temporal_priority:
  fixes son father :: "'e"
    and comesFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and orderOfNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and beganBefore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and present :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "comesFrom son father"
      "(\<forall> x y. comesFrom x y \<longrightarrow> orderOfNature y x)"
      "(\<forall> t. present father t \<longrightarrow> present son t)"
      "(\<forall> x y. beganBefore x y \<longrightarrow> (\<exists> t. present x t \<and> \<not> present y t))"
  shows "orderOfNature father son \<and> \<not> beganBefore father son"
  using assms by blast

lemma equal_greatness_of_the_father_and_son:
  fixes father son :: "'e"
    and nature :: "'e \<Rightarrow> 'f"
    and measure :: "'f \<Rightarrow> 'g"
    and greatness :: "'e \<Rightarrow> 'g"
  assumes "nature father = nature son"
      "(\<forall> p. greatness p = measure (nature p))"
  shows "greatness father = greatness son"
  using assms by simp

lemma the_word_in_the_speaker_and_the_speaker_in_the_word:
  fixes father son :: "'e"
    and conceivedBy expressedBy presentIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conceivedBy son father"
      "expressedBy father son"
      "(\<forall> w s. conceivedBy w s \<longrightarrow> presentIn w s)"
      "(\<forall> x w. expressedBy x w \<longrightarrow> presentIn x w)"
  shows "presentIn son father \<and> presentIn father son"
  using assms by blast

lemma equal_power_follows_equal_natural_perfection:
  fixes father son :: "'e"
    and perfection :: "'e \<Rightarrow> 'f"
    and efficacy :: "'f \<Rightarrow> 'g"
    and power :: "'e \<Rightarrow> 'g"
  assumes "perfection father = perfection son"
      "(\<forall> p. power p = efficacy (perfection p))"
  shows "power father = power son"
  using assms by simp

lemma a_mission_with_prior_presence:
  fixes son father :: "'e"
    and world :: "'g"
    and fromPerson :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and newMode alreadyIn :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and sentTo :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "fromPerson son father"
      "newMode son world"
      "alreadyIn son world"
      "(\<forall> p s w. fromPerson p s \<longrightarrow> newMode p w \<longrightarrow> sentTo p w)"
  shows "sentTo son world \<and> alreadyIn son world"
  using assms by blast

lemma temporal_mission_and_eternal_origin:
  fixes son :: "'e"
    and origin :: "'e \<Rightarrow> bool"
    and newMode sent :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and early late :: "'t"
  assumes "origin son"
      "\<not> newMode son early"
      "newMode son late"
      "(\<forall> x t. sent x t \<longleftrightarrow> origin x \<and> newMode x t)"
  shows "origin son \<and> \<not> sent son early \<and> sent son late"
  using assms by blast

lemma the_invisible_mission_requires_sanctifying_grace:
  fixes p :: "'e"
    and sent :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and freeEnjoyment graced :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. sent p x \<longrightarrow> freeEnjoyment x)"
      "(\<forall> x. freeEnjoyment x \<longrightarrow> graced x)"
  shows "(\<forall> x. sent p x \<longrightarrow> graced x)"
  using assms by blast

lemma the_father_cannot_be_sent:
  fixes father :: "'e"
    and fromPerson :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sent :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> p g. sent p g \<longrightarrow> (\<exists> s. fromPerson p s))"
      "(\<forall> s. \<not> fromPerson father s)"
  shows "(\<forall> g. \<not> sent father g)"
  using assms by blast

lemma both_son_and_spirit_are_invisibly_sent:
  fixes father son spirit :: "'e"
    and indwells fromAnother sent :: "'e \<Rightarrow> bool"
  assumes "indwells father \<and> indwells son \<and> indwells spirit"
      "\<not> fromAnother father \<and> fromAnother son \<and> fromAnother spirit"
      "(\<forall> p. sent p \<longleftrightarrow> indwells p \<and> fromAnother p)"
  shows "\<not> sent father \<and> sent son \<and> sent spirit"
  using assms by blast

lemma new_grace_and_new_indwelling:
  fixes early late :: "'t"
    and enjoys :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and receivesMission :: "'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "(\<forall> x t u. \<not> enjoys x t \<longrightarrow> enjoys x u \<longrightarrow> receivesMission x u)"
  shows "(\<forall> x. (\<not> enjoys x early \<and> enjoys x late) \<longrightarrow> enjoys x late \<and> receivesMission x late)"
  using assms by blast

lemma visible_signs_make_invisible_sanctification_manifest:
  fixes human :: "'e"
    and grace :: "'f"
    and invisible visibleSign :: "'f \<Rightarrow> bool"
    and shownBy :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and fittedTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "invisible grace"
      "(\<forall> x. invisible x \<longrightarrow> (\<exists> s. shownBy x s \<and> visibleSign s))"
      "(\<forall> s. visibleSign s \<longrightarrow> fittedTo s human)"
  shows "(\<exists> s. shownBy grace s \<and> fittedTo s human)"
  using assms by blast

lemma two_accounts_of_the_sender:
  fixes father son spirit :: "'e"
    and grace :: "'f"
    and originates senderAsSource :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and causes senderAsEffect :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "originates father son"
      "(\<forall> x y. originates x y \<longrightarrow> senderAsSource x y)"
      "causes father grace \<and> causes son grace \<and> causes spirit grace"
      "(\<forall> p e. causes p e \<longrightarrow> senderAsEffect p e)"
  shows "senderAsSource father son \<and> senderAsEffect father grace \<and> senderAsEffect son grace \<and> senderAsEffect spirit grace"
  using assms by blast

end
