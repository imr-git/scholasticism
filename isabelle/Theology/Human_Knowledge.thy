theory Human_Knowledge
  imports Integral_Humanity Aquinas_IntellectualFaculty Aquinas_Vision Fullness_Of_Grace
begin

lemma a_perfected_human_intellect_has_an_act_of_its_own:
  fixes knows created proper divine :: "'act \<Rightarrow> bool"
  assumes "\<exists>a. proper a \<and> knows a" "\<And>a. proper a \<Longrightarrow> created a" "\<And>a. divine a \<Longrightarrow> \<not> created a"
  shows "\<exists>a. knows a \<and> created a \<and> \<not> divine a" using assms by blast

lemma the_assumed_nature_retains_knowledge_of_first_principles:
  fixes intact natural knows :: "'n \<Rightarrow> bool"
  assumes "intact christ" "\<And>n. intact n \<Longrightarrow> natural n" "\<And>n. natural n \<Longrightarrow> knows n"
  shows "knows christ" using assms by blast

lemma leading_another_to_vision_requires_actuality:
  fixes leads :: "'s \<Rightarrow> 's \<Rightarrow> bool" and capable sees :: "'s \<Rightarrow> bool"
  assumes "leads mediator disciple" "capable disciple" "\<And>a b. leads a b \<Longrightarrow> capable b \<Longrightarrow> sees a"
  shows "sees mediator" using assms by blast

lemma receptive_capacity_can_exceed_unaided_power:
  "\<exists>receives by_itself. receives True \<and> \<not> by_itself True \<and> \<not> (\<forall>s. receives s \<longrightarrow> by_itself s)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp

lemma knowing_in_the_word_and_through_a_created_species:
  "\<exists>vision through_species faith. vision True \<and> through_species True \<and>
    (\<forall>p. faith p \<longrightarrow> \<not> vision p) \<and> \<not> (\<forall>p. vision p \<longrightarrow> \<not> through_species p)"
  by (rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. \<not> p"])
    (simp add: all_bool_eq)

lemma abstraction_supplies_an_acquired_intelligible:
  fixes image :: "'f" and potential understood received :: "'f \<Rightarrow> bool"
    and abstracts :: "'a \<Rightarrow> 'f \<Rightarrow> bool" and agent_power :: "'a \<Rightarrow> bool"
  assumes sensible: "potential image" and act: "understood image"
    and reduction: "\<forall>f. potential f \<longrightarrow> understood f \<longrightarrow> (\<exists>a. abstracts a f)"
    and office: "\<forall>a f. abstracts a f \<longrightarrow> agent_power a"
    and receptive: "\<And>a f. abstracts a f \<Longrightarrow> received f"
  shows "\<exists>a. agent_power a \<and> abstracts a image \<and> received image"
  using an_actual_intelligible_requires_an_actualizing_principle[OF sensible act reduction office] receptive by blast

lemma discovery_is_one_way_of_acquiring_knowledge:
  "\<exists>discovers taught acquired. (\<forall>a. acquired a = (discovers a \<or> taught a)) \<and>
    acquired True \<and> \<not> taught True"
  by (rule exI[of _ "\<lambda>a. a"], rule exI[of _ "\<lambda>a. \<not> a"], rule exI[of _ "\<lambda>_. True"]) simp

lemma seeing_the_essence_without_comprehending_it:
  fixes created sees comprehends unlimited :: "'s \<Rightarrow> bool"
  assumes soul: "created christ" and vision: "sees christ" and finite: "\<forall>s. created s \<longrightarrow> \<not> unlimited s"
    and adequate: "\<forall>s. comprehends s \<longrightarrow> unlimited s"
  shows "sees christ \<and> \<not> comprehends christ"
  using vision_falls_short_of_comprehension[OF finite adequate] soul vision by blast

lemma the_judges_scope_and_unactualized_divine_possibilities:
  fixes created comprehends :: "'s \<Rightarrow> bool" and knows :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
    and actual created_possible possible judges :: "'e \<Rightarrow> bool"
  assumes soul: "created christ" and jurisdiction: "\<And>e. actual e \<Longrightarrow> judges e"
    and office: "\<And>e. judges e \<Longrightarrow> knows christ e" and creature: "\<And>e. created_possible e \<Longrightarrow> knows christ e"
    and exhaustive: "\<forall>s. (\<forall>e. possible e \<longrightarrow> knows s e) \<longrightarrow> comprehends s"
    and finite: "\<forall>s. created s \<longrightarrow> \<not> comprehends s"
  shows "(\<forall>e. actual e \<longrightarrow> knows christ e) \<and> (\<forall>e. created_possible e \<longrightarrow> knows christ e) \<and>
    (\<exists>e. possible e \<and> \<not> actual e \<and> \<not> created_possible e \<and> \<not> knows christ e)"
  using all_possible_effects_would_comprehend_power[OF exhaustive finite] soul jurisdiction office creature by blast

lemma knowing_potentialities_through_a_single_power:
  fixes knows_outcome :: "nat \<Rightarrow> bool"
  assumes "known_power" "\<And>n. known_power \<Longrightarrow> knows_outcome n"
  shows "(\<forall>n. knows_outcome n) \<and> (\<forall>b. \<exists>n. b < n \<and> knows_outcome n)"
  using assms by (metis lessI)

lemma an_unbounded_family_can_be_properly_contained:
  "\<exists>family :: nat \<times> bool \<Rightarrow> bool. (\<forall>n. family (n,True)) \<and>
    (\<forall>n. \<not> family (n,False)) \<and> (\<forall>n. \<exists>m. n < m \<and> family (m,True))"
  apply (rule exI[of _ snd]) by (simp, metis lessI)

lemma greater_participated_light_and_more_perfect_vision:
  fixes near light sight :: "'s \<Rightarrow> nat"
  assumes "\<And>s. other s \<Longrightarrow> near s < near christ"
    "\<And>p q. near p < near q \<Longrightarrow> light p < light q"
    "\<And>p q. light p < light q \<Longrightarrow> sight p < sight q"
  shows "\<forall>s. other s \<longrightarrow> sight s < sight christ" using assms by blast

lemma an_impressed_form_actualizes_receptive_capacity:
  fixes within known :: "'o \<Rightarrow> bool" and impressed :: "'f \<Rightarrow> bool" and represents :: "'f \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "\<And>x. within x \<Longrightarrow> \<exists>f. impressed f \<and> represents f x"
    "\<And>f x. impressed f \<Longrightarrow> represents f x \<Longrightarrow> known x"
  shows "\<forall>x. within x \<longrightarrow> known x" using assms by blast

lemma the_agent_intellect_would_otherwise_be_idle:
  assumes "retained" "retained \<Longrightarrow> exercises" "exercises \<Longrightarrow> \<exists>f. abstracted f"
    "\<And>f. abstracted f \<Longrightarrow> received f"
  shows "\<exists>f. abstracted f \<and> received f" using assms by blast

lemma the_bound_on_actual_generation_leaves_potential_cases:
  fixes limit :: nat
  assumes "\<And>n. occurs n \<Longrightarrow> n \<le> limit" "\<And>b. \<exists>n. b < n \<and> possible n"
  shows "\<exists>n. possible n \<and> \<not> occurs n"
  using assms(2)[of limit] assms(1) by (meson not_less)

lemma a_common_medium_can_leave_unequal_vision:
  "\<exists>(medium :: bool \<Rightarrow> unit) (degree :: bool \<Rightarrow> nat).
    medium False = medium True \<and> degree False < degree True"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>s. if s then 1 else 0"]) simp

end
