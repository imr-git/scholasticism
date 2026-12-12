theory Aquinas_IntellectualFaculty
  imports Aquinas_VitalPowers
begin

lemma the_created_intellectual_power_differs_from_essence:
  fixes intellect essence :: "'e"
    and thinking existing :: "'f"
    and actualizes :: "'e \<Rightarrow> 'f"
  assumes "actualizes intellect = thinking"
      "actualizes essence = existing"
      "thinking \<noteq> existing"
  shows "intellect \<noteq> essence"
  using assms by metis

lemma learning_instantiates_reception_in_the_broad_sense:
  fixes learner :: "'e"
    and truth :: "'f"
    and initiallyPotential laterActual receives :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and receptive :: "'e \<Rightarrow> bool"
  assumes "initiallyPotential learner truth"
      "laterActual learner truth"
      "(\<forall> x f. initiallyPotential x f \<longrightarrow> laterActual x f \<longrightarrow> receives x f)"
      "(\<forall> x f. receives x f \<longrightarrow> receptive x)"
  shows "receptive learner"
  using assms by blast

lemma an_actual_intelligible_requires_an_actualizing_principle:
  fixes sensed :: "'f"
    and potentiallyIntelligible understood :: "'f \<Rightarrow> bool"
    and abstracts :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and agentPower :: "'e \<Rightarrow> bool"
  assumes "potentiallyIntelligible sensed"
      "understood sensed"
      "(\<forall> f. potentiallyIntelligible f \<longrightarrow> understood f \<longrightarrow> (\<exists> x. abstracts x f))"
      "(\<forall> x f. abstracts x f \<longrightarrow> agentPower x)"
  shows "(\<exists> x. agentPower x \<and> abstracts x sensed)"
  using assms by blast

lemma participated_intellectual_light_is_intrinsic_to_the_soul:
  fixes human divine :: "'e"
    and abstraction :: "'f"
    and personallyPerforms :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and intrinsicPower :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and participates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "personallyPerforms human abstraction"
      "(\<forall> x obj. personallyPerforms x obj \<longrightarrow> intrinsicPower x obj)"
      "participates human divine"
  shows "intrinsicPower human abstraction \<and> participates human divine"
  using assms by blast

lemma agent_intellects_are_individuated_by_their_bearers:
  fixes firstSoul secondSoul :: "'e"
    and agentOf :: "'e \<Rightarrow> 'f"
    and bearer :: "'f \<Rightarrow> 'e"
  assumes "firstSoul \<noteq> secondSoul"
      "(\<forall> x. bearer (agentOf x) = x)"
  shows "agentOf firstSoul \<noteq> agentOf secondSoul"
  using assms by metis

lemma intellectual_memory_as_retaining_an_unconsidered_species:
  fixes species :: "'e"
    and learned retained considered :: "'e \<Rightarrow> bool"
    and memoryInBroadSense :: "bool"
  assumes "learned species"
      "\<not> considered species"
      "(\<forall> x. learned x \<longrightarrow> retained x)"
      "((\<exists> x. retained x \<and> \<not> considered x)) \<longrightarrow> memoryInBroadSense"
  shows "memoryInBroadSense"
  using assms by blast

lemma retention_and_reception_belong_to_one_possible_intellect:
  fixes memory reception :: "'e"
    and intelligible :: "'f"
    and formalObject :: "'e \<Rightarrow> 'f"
    and mode :: "'e \<Rightarrow> 'f"
    and receptiveMode :: "'f"
  assumes "formalObject memory = intelligible \<and> formalObject reception = intelligible"
      "mode memory = receptiveMode \<and> mode reception = receptiveMode"
      "(\<forall> x y. formalObject x = formalObject y \<longrightarrow> mode x = mode y \<longrightarrow> x = y)"
  shows "memory = reception"
  using assms by metis

lemma reasoning_starts_and_ends_in_the_power_of_understanding:
  fixes reason understanding :: "'e"
    and initialPrinciple conclusion :: "'f"
    and powerAt :: "'f \<Rightarrow> 'e"
  assumes "powerAt initialPrinciple = understanding"
      "powerAt conclusion = reason"
      "powerAt initialPrinciple = powerAt conclusion"
  shows "reason = understanding"
  using assms by metis

lemma higher_and_lower_reason_share_a_faculty_across_distinct_offices:
  fixes eternal temporal :: "'e"
    and wisdom science :: "'f"
    and powerAt habitAt :: "'e \<Rightarrow> 'f"
  assumes "powerAt temporal = powerAt eternal"
      "habitAt eternal = wisdom"
      "habitAt temporal = science"
      "wisdom \<noteq> science"
  shows "powerAt temporal = powerAt eternal \<and> habitAt temporal \<noteq> habitAt eternal"
  using assms by metis

lemma one_possible_intellect_is_named_at_several_stages:
  fixes capacity science contemplation :: "'e"
    and faculty :: "'e \<Rightarrow> 'f"
    and bearer :: "'f"
    and secondAct :: "'e \<Rightarrow> bool"
  assumes "faculty capacity = bearer"
      "faculty science = bearer"
      "faculty contemplation = bearer"
      "secondAct contemplation"
      "\<not> secondAct capacity"
  shows "faculty capacity = faculty science \<and> faculty science = faculty contemplation \<and> capacity \<noteq> contemplation"
  using assms by metis

lemma practical_and_speculative_thought_share_a_formal_object:
  fixes practical speculative :: "'e"
    and truth :: "'f"
    and objectOf :: "'e \<Rightarrow> 'f"
    and facultyFor :: "'f \<Rightarrow> 'e"
    and exercisedPower :: "'e \<Rightarrow> 'e"
  assumes "objectOf practical = truth"
      "objectOf speculative = truth"
      "(\<forall> a. exercisedPower a = facultyFor (objectOf a))"
  shows "exercisedPower practical = exercisedPower speculative"
  using assms by metis

lemma synderesis_is_the_habit_of_practical_first_principles:
  fixes synderesis firstPractical :: "'e"
    and graspedBy :: "'e \<Rightarrow> 'e"
    and naturalHabit power :: "'e \<Rightarrow> bool"
  assumes "graspedBy firstPractical = synderesis"
      "naturalHabit (graspedBy firstPractical)"
      "(\<forall> h. naturalHabit h \<longrightarrow> \<not> power h)"
  shows "naturalHabit synderesis \<and> \<not> power synderesis"
  using assms by metis

lemma conscience_applies_knowledge_to_an_individual_deed:
  fixes conscience :: "'e"
    and act :: "'f"
    and applies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and operation faculty :: "'e \<Rightarrow> bool"
  assumes "applies conscience act"
      "(\<forall> x d. applies x d \<longrightarrow> operation x)"
      "(\<forall> x. operation x \<longrightarrow> \<not> faculty x)"
  shows "operation conscience \<and> \<not> faculty conscience"
  using assms by blast

end
