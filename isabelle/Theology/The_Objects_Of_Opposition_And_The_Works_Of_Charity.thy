theory The_Objects_Of_Opposition_And_The_Works_Of_Charity
  imports Aquinas_Prologues
begin

datatype contrary_to_peace = InwardDiscord | SpokenContention | SchismOffense | QuarrelOffense | CivicSedition | WarOffense
datatype peace_opposition_mode = InwardMode | SpeechMode | DeedMode

fun opposition_mode :: "contrary_to_peace \<Rightarrow> peace_opposition_mode" where
  "opposition_mode InwardDiscord = InwardMode"
| "opposition_mode SpokenContention = SpeechMode"
| "opposition_mode SchismOffense = DeedMode"
| "opposition_mode QuarrelOffense = DeedMode"
| "opposition_mode CivicSedition = DeedMode"
| "opposition_mode WarOffense = DeedMode"

definition first_deed_list :: "contrary_to_peace \<Rightarrow> bool" where
  "first_deed_list c \<longleftrightarrow> c = SchismOffense \<or> c = QuarrelOffense \<or> c = WarOffense"

definition later_deed_list :: "contrary_to_peace \<Rightarrow> bool" where
  "later_deed_list c \<longleftrightarrow> first_deed_list c \<or> c = CivicSedition"

lemma opposition_to_faith_and_opposition_to_its_confession_are_distinguished_by_what_is_opposed:
  fixes objectOf :: "'o \<Rightarrow> 'o"
    and unbelief blasphemy faith confession :: "'o"
  assumes "objectOf unbelief = faith"
    "objectOf blasphemy = confession"
    "faith \<noteq> confession"
  shows "objectOf unbelief \<noteq> objectOf blasphemy \<and> unbelief \<noteq> blasphemy"
  using assms by auto

lemma fraternal_correction_as_spiritual_alms_falls_under_beneficence_while_the_converse_requires_another_premise:
  fixes corrects alms benefits :: "'a \<Rightarrow> bool"
    and materialGift :: "'a"
  assumes "\<forall> a. corrects a \<longrightarrow> alms a"
    "\<forall> a. alms a \<longrightarrow> benefits a"
    "alms materialGift \<and> \<not> corrects materialGift"
  shows "(\<forall> a. corrects a \<longrightarrow> benefits a) \<and> \<not> (\<forall> a. benefits a \<longrightarrow> corrects a)"
  using assms by blast

lemma sorrow_at_the_divine_good_and_sorrow_at_a_neighbors_good_distinguish_two_oppositions_to_joy:
  fixes sorrows :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and acedia envy :: "'p \<Rightarrow> bool"
    and divine neighboring :: "'g"
    and subject :: "'p"
  assumes "\<forall> p. acedia p \<longleftrightarrow> sorrows p divine"
    "\<forall> p. envy p \<longleftrightarrow> sorrows p neighboring"
    "sorrows subject neighboring \<and> \<not> sorrows subject divine"
  shows "envy subject \<and> \<not> acedia subject \<and> \<not> (\<forall> p. envy p \<longrightarrow> acedia p)"
  using assms by blast

lemma the_inward_spoken_and_outward_division_of_opposition_to_peace_places_the_three_initial_examples_in_the_same_mode:
  "opposition_mode InwardDiscord \<noteq> opposition_mode SpokenContention \<and>
   (\<forall>c. first_deed_list c \<longrightarrow> opposition_mode c = DeedMode) \<and>
   (SchismOffense \<noteq> QuarrelOffense \<and> opposition_mode SchismOffense = opposition_mode QuarrelOffense)"
  by (auto simp: first_deed_list_def)

lemma the_later_list_adds_sedition_without_changing_the_earlier_classification_of_deeds:
  "(\<forall>c. later_deed_list c \<longrightarrow> opposition_mode c = DeedMode) \<and>
   (\<exists>c. later_deed_list c \<and> \<not> first_deed_list c)"
proof -
  have initial: "\<forall>c. first_deed_list c \<longrightarrow> opposition_mode c = DeedMode"
    by (rule conjunct1[OF conjunct2[OF the_inward_spoken_and_outward_division_of_opposition_to_peace_places_the_three_initial_examples_in_the_same_mode]])
  have all_deeds: "\<forall>c. later_deed_list c \<longrightarrow> opposition_mode c = DeedMode" using initial by (auto simp: later_deed_list_def)
  have witness: "later_deed_list CivicSedition \<and> \<not> first_deed_list CivicSedition" by (simp add: later_deed_list_def first_deed_list_def)
  from all_deeds witness show ?thesis by blast
qed

lemma one_deed_can_be_an_unjust_injury_and_also_a_stumbling_block_on_distinct_grounds:
  fixes unjustInjury stumblingBlock againstJustice againstCharity :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "unjustInjury deed \<and> stumblingBlock deed"
    "\<forall> a. unjustInjury a \<longrightarrow> againstJustice a"
    "\<forall> a. stumblingBlock a \<longrightarrow> againstCharity a"
  shows "(againstJustice deed \<and> againstCharity deed) \<and> \<not> (\<forall> a. againstJustice a \<longrightarrow> \<not> againstCharity a)"
  using assms by blast

end
