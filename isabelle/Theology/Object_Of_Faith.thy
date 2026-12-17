theory Object_Of_Faith
  imports Sacred_Doctrine
begin

lemma one_ground_many_topics:
  assumes "\<And>p. believed p \<Longrightarrow> ground p = first_truth"
    "\<And>p. believed p \<Longrightarrow> about_god p \<or> ordered_to_god p"
    "believed p" "believed q" "\<not> about_god q"
  shows "ground p = ground q \<and> ordered_to_god q"
  using assms by auto

lemma enunciation_reaches_a_simple_thing:
  assumes "simple t" "\<exists>p. expresses p t"
    "\<And>p x. expresses p x \<Longrightarrow> complex p"
  shows "\<exists>p. complex p \<and> expresses p t \<and> simple t"
  using assms by blast

lemma faith_excludes_false:
  assumes "\<And>p. believed p \<Longrightarrow> ground p = first_truth"
    "\<And>p. ground p = first_truth \<Longrightarrow> true_of p"
  shows "\<forall>p. \<not> true_of p \<longrightarrow> \<not> believed p"
  using assms by auto

lemma a_demonstration_cannot_contradict_faith:
  assumes authority: "\<And>p. article p \<Longrightarrow> ground p = first_truth"
    and veracity: "\<And>p. ground p = first_truth \<Longrightarrow> true_of p"
    and sound: "\<And>p. demonstrable p \<Longrightarrow> true_of p"
    and opposition: "\<And>p. true_of p \<Longrightarrow> \<not> true_of (contrary p)"
  shows "\<forall>p. article p \<longrightarrow> \<not> demonstrable (contrary p)"
proof -
  have faithful: "\<And>p. article p \<Longrightarrow> true_of p"
    using authority veracity by blast
  from argument_from_articles[where article=article and true_claim=true_of and demonstrated=demonstrable and contrary=contrary
      and accepted=true_of and follows="\<lambda>p q. true_of p \<longrightarrow> true_of q",
      OF faithful sound opposition] show ?thesis by blast
qed

lemma vision_and_faith_in_one_knower:
  assumes "\<And>k p. faith k p \<Longrightarrow> \<not> compels k p"
    "\<And>k p. opinion k p \<Longrightarrow> \<not> compels k p"
    "\<And>k p. sees k p \<Longrightarrow> compels k p" "\<And>k p. knows k p \<Longrightarrow> sees k p"
  shows "(\<forall>k p. sees k p \<longrightarrow> \<not> faith k p \<and> \<not> opinion k p) \<and>
    (\<forall>k p. knows k p \<longrightarrow> \<not> faith k p)"
  using assms by blast

lemma what_one_believes_another_sees:
  "\<exists>(faith :: bool \<Rightarrow> unit \<Rightarrow> bool) sees.
    (\<forall>k p. faith k p \<longrightarrow> \<not> sees k p) \<and> faith False () \<and> sees True ()"
  apply (rule exI[of _ "\<lambda>k _. \<not> k"])
  apply (rule exI[of _ "\<lambda>k _. k"])
  by simp

datatype paschal_event = Passion | Death | Burial | Resurrection

fun difficulty :: "paschal_event \<Rightarrow> bool" where
  "difficulty Resurrection = True"
| "difficulty _ = False"

lemma distinction_by_difficulty:
  "difficulty Passion = difficulty Death \<and> difficulty Death = difficulty Burial \<and>
    difficulty Resurrection \<noteq> difficulty Passion"
  by simp

lemma growth_in_explicitation:
  assumes "\<And>p. early p \<Longrightarrow> late p"
    "\<And>p. late p \<Longrightarrow> \<exists>q. early q \<and> includes q p"
    "\<And>a b c. includes a b \<Longrightarrow> includes b c \<Longrightarrow> includes a c"
    "\<exists>p. late p \<and> \<not> early p"
  shows "(\<forall>c. (\<exists>p. late p \<and> includes p c) = (\<exists>p. early p \<and> includes p c)) \<and>
    \<not> (\<forall>p. late p \<longrightarrow> early p)"
  using assms by blast

datatype creed_topic = Unity | Father | Son | Spirit | Creation | Sanctification
  | ResurrectionOfFlesh | EternalLife | Conception | Nativity | PassionOfChrist | Descent
  | ResurrectionOfChrist | Ascension | Judgment

definition elements :: "creed_topic list" where
  "elements = [Unity, Father, Son, Spirit, Creation, Sanctification, ResurrectionOfFlesh,
    EternalLife, Conception, Nativity, PassionOfChrist, Descent, ResurrectionOfChrist, Ascension, Judgment]"

fun fourteen :: "creed_topic \<Rightarrow> creed_topic" where
  "fourteen EternalLife = ResurrectionOfFlesh" | "fourteen t = t"

fun twelve :: "creed_topic \<Rightarrow> creed_topic" where
  "twelve Son = Father" | "twelve Spirit = Father" | "twelve Nativity = Conception" | "twelve t = t"

lemma two_enumerations_of_the_creed:
  "length (remdups (map fourteen elements)) = 14 \<and> length (remdups (map twelve elements)) = 12"
  by (simp add: elements_def)

lemma a_creed_for_many_hearers:
  assumes "\<And>p. article p \<Longrightarrow> included p"
    "\<And>h p. receives_creed h \<Longrightarrow> included p \<Longrightarrow> offered h p"
  shows "\<forall>h. receives_creed h \<longrightarrow> (\<forall>p. article p \<longrightarrow> offered h p)"
  using assms by blast

lemma authority_to_issue_a_creed:
  assumes "\<And>office. issue office \<Longrightarrow> final_judgment office"
    "\<And>office. final_judgment office \<Longrightarrow> office = pontiff"
    "final_judgment pontiff" "\<And>office. final_judgment office \<Longrightarrow> issue office"
  shows "\<forall>office. issue office = (office = pontiff)"
proof (intro allI iffI)
  fix office
  assume "issue office"
  then have "final_judgment office" by (rule assms(1))
  then show "office = pontiff" by (rule assms(2))
next
  fix office
  assume same: "office = pontiff"
  have "issue pontiff" by (rule assms(4)[OF assms(3)])
  then show "issue office" by (simp only: same)
qed

end
