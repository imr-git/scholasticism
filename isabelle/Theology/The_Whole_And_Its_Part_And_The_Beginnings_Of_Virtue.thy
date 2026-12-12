theory The_Whole_And_Its_Part_And_The_Beginnings_Of_Virtue
  imports Moral_Habit_Causes Aquinas_HumanKnowledge Aquinas_AngelicKnowledge
begin

lemma voluntary_exercise_can_depend_on_a_power_belonging_to_human_nature:
  fixes usesPower choosesAct :: "'t \<Rightarrow> bool" and reason :: bool
  assumes "usesPower exercise" "\<not> choosesAct occasionOfRest"
    "\<forall>t. usesPower t \<longrightarrow> choosesAct t" "\<forall>t. choosesAct t \<longrightarrow> reason"
  shows "reason \<and> choosesAct exercise \<and> \<not> usesPower occasionOfRest \<and> exercise \<noteq> occasionOfRest"
  using assms by metis

lemma a_common_range_of_bodily_disposition_allows_different_individual_degrees:
  "\<exists>degree :: bool \<Rightarrow> nat. (\<forall>p. 1 \<le> degree p \<and> degree p \<le> 2) \<and> degree False < degree True"
  by (rule exI[of _ "\<lambda>p. if p then 2 else 1"], auto)

lemma natural_recovery_and_physician_assisted_recovery_differ_in_their_causal_histories:
  fixes natural aid recovery :: "'h \<Rightarrow> bool"
  assumes "natural unaided \<and> natural assisted" "\<not> aid unaided" "aid assisted"
    "natural unaided \<longrightarrow> recovery unaided" "natural assisted \<longrightarrow> aid assisted \<longrightarrow> recovery assisted"
  shows "recovery unaided \<and> recovery assisted \<and> unaided \<noteq> assisted \<and>
    \<not> (\<forall>h. natural h \<longrightarrow> recovery h \<longrightarrow> \<not> aid h)"
  using assms by metis

lemma two_terms_received_from_sense_can_ground_an_immediate_judgment_about_whole_and_part:
  fixes sensible senseAlone :: "'i \<Rightarrow> bool" and represents :: "'i \<Rightarrow> 'f \<Rightarrow> bool"
    and abstracted actual :: "'f \<Rightarrow> bool" and judges :: bool
  assumes seen: "sensible wholeImage \<and> sensible partImage"
    and contents: "represents wholeImage wholeTerm \<and> represents partImage partTerm"
    and abstraction: "\<forall>i f. sensible i \<longrightarrow> represents i f \<longrightarrow> abstracted f"
    and light: "\<forall>f. abstracted f \<longrightarrow> actual f" and limit: "\<forall>i f. represents i f \<longrightarrow> abstracted f \<longrightarrow> \<not> senseAlone i"
    and immediate: "actual wholeTerm \<longrightarrow> actual partTerm \<longrightarrow> judges"
  shows "judges \<and> actual wholeTerm \<and> actual partTerm \<and> \<not> senseAlone wholeImage \<and> \<not> senseAlone partImage"
proof -
  have w: "actual wholeTerm \<and> \<not> senseAlone wholeImage"
    by (rule Aquinas_HumanKnowledge.sensory_origin_and_intellectual_actualization_both_contribute
      [where sensible=sensible and represents=represents and abstracted=abstracted and actual=actual
      and sufficientAlone=senseAlone and image=wholeImage and nature=wholeTerm, OF conjunct1[OF seen] conjunct1[OF contents] abstraction light limit])
  have p: "actual partTerm \<and> \<not> senseAlone partImage"
    by (rule Aquinas_HumanKnowledge.sensory_origin_and_intellectual_actualization_both_contribute
      [where sensible=sensible and represents=represents and abstracted=abstracted and actual=actual
      and sufficientAlone=senseAlone and image=partImage and nature=partTerm, OF conjunct2[OF seen] conjunct2[OF contents] abstraction light limit])
  show ?thesis using w p immediate by blast
qed

lemma a_positive_remainder_makes_a_finite_whole_greater_than_its_part:
  fixes part remainder whole :: nat
  assumes "0 < remainder" "whole = part + remainder"
  shows "part < whole"
  using assms by simp

lemma the_seeds_of_virtue_and_a_gentle_temperament_can_precede_the_completed_virtue:
  fixes inclines seed temperament begins needsPractice formed :: "'p \<Rightarrow> bool" and p :: 'p
  assumes naturalEnd: "inclines p" and commonRight: "\<forall>x. inclines x \<longrightarrow> seed x"
    and gentle: "temperament p" and beginnings: "\<forall>x. temperament x \<longrightarrow> begins x"
    and exercise: "needsPractice p" and mature: "\<forall>x. formed x \<longrightarrow> \<not> needsPractice x"
  shows "seed p \<and> begins p \<and> \<not> formed p \<and> \<not> (\<forall>x. seed x \<longrightarrow> formed x)"
proof -
  have b: "begins p \<and> \<not> formed p"
    by (rule Moral_Habit_Causes.natural_beginning_and_acquired_completion
      [where naturalAptitude=temperament and beginning=begins and needsExercise=needsPractice and complete=formed
      and p=p, OF gentle beginnings exercise mature])
  show ?thesis using b naturalEnd commonRight by blast
qed

lemma an_angel_can_have_a_connatural_medium_of_knowledge_distinct_from_its_essence:
  fixes known :: "'obj \<Rightarrow> bool" and adequate :: "'f \<Rightarrow> 'obj \<Rightarrow> bool" and through :: "'obj \<Rightarrow> 'f \<Rightarrow> bool"
    and natural abstracted connatural :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and needsSense :: "'e \<Rightarrow> bool"
  assumes limited: "\<exists>x. known x \<and> \<not> adequate essence x"
    and medium: "\<forall>x f. through x f \<longrightarrow> adequate f x" and forms: "\<forall>x. known x \<longrightarrow> (\<exists>f. through x f)"
    and naturalKnowledge: "\<forall>x f. through x f \<longrightarrow> natural f angel"
    and sources: "\<forall>f. natural f angel \<longrightarrow> abstracted f angel \<or> connatural f angel"
    and abstraction: "\<forall>f. abstracted f angel \<longrightarrow> needsSense angel" and separate: "\<not> needsSense angel"
  shows "\<exists>x f. through x f \<and> f \<noteq> essence \<and> connatural f angel"
proof -
  have distinct: "\<exists>x f. through x f \<and> f \<noteq> essence"
    by (rule Aquinas_AngelicKnowledge.one_finite_essence_cannot_represent_every_object
      [where essence=essence and known=known and adequate=adequate and knownThrough=through, OF limited medium forms])
  have innate: "\<forall>f. natural f angel \<longrightarrow> connatural f angel"
    by (rule Aquinas_AngelicKnowledge.connatural_species_without_sensory_abstraction
      [where naturalForm=natural and abstracted=abstracted and connatural=connatural and needsSense=needsSense and angel=angel,
      OF sources abstraction separate])
  show ?thesis using distinct naturalKnowledge innate by blast
qed

lemma the_need_for_several_habits_does_not_uniformly_determine_their_origin:
  fixes necessary fromNature :: "'h \<Rightarrow> bool"
  assumes "necessary first \<and> necessary further" "fromNature first" "\<not> fromNature further"
  shows "(\<exists>h. necessary h \<and> fromNature h) \<and> (\<exists>h. necessary h \<and> \<not> fromNature h) \<and>
    first \<noteq> further \<and> \<not> (\<forall>h. necessary h \<longrightarrow> fromNature h)"
  using assms by metis

end

