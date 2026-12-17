theory Aquinas_OriginAndANewModeOfPresence
  imports Aquinas_EqualPowerAndTheOriginOfItsExercise
begin

lemma ranking_every_sender_above_the_one_sent_would_exclude_sending_among_equal_persons:
  fixes divine :: "'person \<Rightarrow> bool"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> nat"
  assumes "\<forall> p q. divine p \<longrightarrow> divine q \<longrightarrow> degree p = degree q"
    "\<forall> p q. sends p q \<longrightarrow> degree q < degree p"
  shows "\<not> (\<exists> p q. divine p \<and> divine q \<and> sends p q)"
  using assms by (metis less_irrefl_nat)

lemma transferring_the_spatial_sense_of_sending_to_an_inseparable_pair_excludes_the_mission:
  fixes father son :: "'person"
    and sentBy locallyRemoved separable :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p q. sentBy p q \<longrightarrow> locallyRemoved p q"
    "\<forall> p q. locallyRemoved p q \<longrightarrow> separable p q"
    "\<not> separable son father"
  shows "\<not> locallyRemoved son father \<and> \<not> sentBy son father"
  using assms by blast

lemma jeromes_argument_from_the_sending_of_wrath_concerns_what_god_has_by_nature:
  fixes wrath :: "'kind"
    and saidToBeSent provoked inseparable intrinsic :: "'kind \<Rightarrow> bool"
  assumes "saidToBeSent wrath"
    "provoked wrath"
    "\<forall> x. saidToBeSent x \<longrightarrow> \<not> inseparable x"
    "\<forall> x. intrinsic x \<longrightarrow> inseparable x"
  shows "(provoked wrath \<and> \<not> intrinsic wrath) \<and> \<not> (\<forall> x. saidToBeSent x \<longrightarrow> intrinsic x)"
  using assms by blast

lemma omnipresence_excludes_any_destination_that_a_spatial_mission_requires_to_have_been_unoccupied:
  fixes presentBefore arrives sentThere :: "'kind \<Rightarrow> bool"
  assumes "\<forall> d. presentBefore d"
    "\<forall> d. arrives d \<longrightarrow> \<not> presentBefore d"
    "\<forall> d. sentThere d \<longrightarrow> arrives d"
  shows "(\<forall> d. \<not> arrives d) \<and> \<not> (\<exists> d. sentThere d)"
  proof -
    have no: "\<not> arrives d" for d using an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place[where destination=d and alreadyPresent=presentBefore and newlyArrives=arrives, OF assms(1,2)] .
    show ?thesis using no assms(3) by blast
  qed

lemma the_fathers_sending_in_john_and_his_presence_with_the_son_refute_total_separation:
  fixes father son :: "'person"
    and sends accompanies :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and alone :: "'person \<Rightarrow> bool"
  assumes "sends father son \<and> accompanies father son"
    "\<forall> p q. accompanies p q \<longrightarrow> \<not> alone q"
  shows "(\<exists> p q. sends p q \<and> accompanies p q) \<and> \<not> (\<forall> p q. sends p q \<longrightarrow> alone q)"
  using assms by blast

lemma the_trees_flower_and_the_counsellors_king_exhibit_different_relations_to_a_sender:
  fixes master servant adviser king tree flower :: "'person"
    and commands advises originates sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "commands master servant \<and> advises adviser king \<and> originates tree flower"
    "\<forall> p q. (commands p q \<or> advises p q \<or> originates p q) \<longrightarrow> sends p q"
    "\<not> commands tree flower"
  shows "(sends master servant \<and> sends adviser king \<and> sends tree flower) \<and> \<not> (\<forall> p q. sends p q \<longrightarrow> commands p q)"
  using assms by blast

lemma personal_origin_and_new_visibility_are_jointly_sufficient_at_a_destination_already_occupied:
  fixes father son :: "'person"
    and world :: "'kind"
    and origin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and wasThere visibleBefore visibleNow :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and mission :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "origin son father"
    "wasThere son world"
    "\<not> visibleBefore son world \<and> visibleNow son world"
    "\<forall> p q d. origin p q \<longrightarrow> \<not> visibleBefore p d \<longrightarrow> visibleNow p d \<longrightarrow> mission q p d"
  shows "(mission father son world \<and> wasThere son world) \<and> \<not> (\<forall> p q d. mission p q d \<longrightarrow> \<not> wasThere q d)"
  using assms by blast

lemma inequality_in_command_or_advice_cannot_be_transferred_to_every_mission_by_origin:
  fixes father son :: "'person"
    and mission actsByCommand actsByAdvice :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
    and higherAuthority wiser :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "mission father son"
    "nature father = nature son"
    "\<forall> p q. actsByCommand p q \<longrightarrow> higherAuthority p q"
    "\<forall> p q. actsByAdvice p q \<longrightarrow> wiser p q"
  shows "((\<forall> p q. actsByCommand p q \<longrightarrow> higherAuthority p q) \<and> (\<forall> p q. actsByAdvice p q \<longrightarrow> wiser p q)) \<and> \<not> (\<forall> p q. mission p q \<longrightarrow> nature p \<noteq> nature q)"
  using a_mission_can_manifest_origin_without_inferior_nature[where father=father and son=son and sends=mission and nature=nature, OF assms(1,2)] assms(3,4) by blast

lemma unchanged_presence_before_and_after_the_mission_excludes_both_departure_and_first_local_arrival:
  fixes father son :: "'person"
    and before after leaves arrives :: "'kind \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromPerson son father"
    "\<forall> p. \<not> fromPerson p p"
    "\<forall> d. before d \<and> after d"
    "\<forall> d. leaves d \<longrightarrow> \<not> after d"
    "\<forall> d. arrives d \<longrightarrow> \<not> before d"
  shows "(son \<noteq> father \<and> fromPerson son father) \<and> (\<forall> d. \<not> leaves d \<and> \<not> arrives d)"
  using assms by metis

lemma new_manifestation_in_a_place_of_antecedent_presence_refutes_the_local_motion_rule:
  fixes world :: "'kind"
    and antecedent localArrival nowVisible :: "'kind \<Rightarrow> bool"
  assumes "antecedent world \<and> nowVisible world"
    "\<forall> d. localArrival d \<longrightarrow> \<not> antecedent d"
  shows "(nowVisible world \<and> \<not> localArrival world) \<and> \<not> (\<forall> d. nowVisible d \<longrightarrow> localArrival d)"
  using assms by blast

end
