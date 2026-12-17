theory Lombard_Virtues_And_Law
  imports Lombard_Faith_And_Charity
begin

lemma loss_of_charity_in_a_person_does_not_contradict_its_abiding_kind:
  fixes earlier later :: "'time"
    and charity rulingCupidity :: "'time \<Rightarrow> bool"
  assumes earlierLove: "charity earlier"
    and turned: "rulingCupidity later"
    and opposites: "\<forall>t. rulingCupidity t \<longrightarrow> \<not> charity t"
  shows "charity earlier \<and> \<not> (\<forall>t. charity t)"
  using assms by metis

lemma unequal_gifts_do_not_require_distinct_intrinsic_loves:
  fixes first second :: "'recipient"
    and gift :: "'recipient \<Rightarrow> 'gift"
    and source :: "'recipient \<Rightarrow> 'love"
    and divineLove :: "'love"
  assumes different: "gift first \<noteq> gift second"
    and simple: "\<forall>p. source p = divineLove"
  shows "source first = source second \<and> \<not> (\<forall>x y. source x = source y \<longrightarrow> gift x = gift y)"
  using assms by metis

lemma virtue_can_abide_when_the_present_exercise_has_no_occasion:
  fixes glory :: "'state"
    and courage distress enduresDistress :: "'state \<Rightarrow> bool"
  assumes abiding: "courage glory"
    and rest: "\<not> distress glory"
    and object: "\<forall>s. enduresDistress s \<longrightarrow> distress s"
  shows "courage glory \<and> \<not> enduresDistress glory"
  using assms by metis

lemma abiding_reverence_does_not_require_a_threat_of_separation:
  fixes christ :: "'subject"
    and reverent fearsSeparation :: "'subject \<Rightarrow> bool"
  assumes chaste: "reverent christ"
    and secure: "\<not> fearsSeparation christ"
  shows "\<not> (\<forall>p. reverent p \<longrightarrow> fearsSeparation p)"
  using assms by metis

lemma understanding_extends_to_a_created_spirit:
  fixes angel :: "'object"
    and invisibleSpirit eternal understood contemplatedByWisdom :: "'object \<Rightarrow> bool"
  assumes spiritual: "invisibleSpirit angel"
    and created: "\<not> eternal angel"
    and intellect: "\<forall>x. invisibleSpirit x \<longrightarrow> understood x"
    and wisdom: "\<forall>x. contemplatedByWisdom x \<longrightarrow> eternal x"
  shows "\<exists>x. understood x \<and> \<not> contemplatedByWisdom x"
  using assms by metis

lemma equal_habits_can_be_distinguished_in_their_outward_exercise:
  fixes first second :: "'virtue"
    and habit :: "'virtue \<Rightarrow> 'degree"
    and exercise :: "'virtue \<Rightarrow> 'work"
  assumes equalHabit: "habit first = habit second"
    and excellence: "exercise first \<noteq> exercise second"
  shows "\<not> (\<forall>x y. habit x = habit y \<longrightarrow> exercise x = exercise y)"
  using assms by metis

lemma two_tables_refer_each_command_to_one_of_the_loves:
  fixes firstTable secondTable servedByGodLove servedByNeighborLove :: "'command \<Rightarrow> bool"
  assumes tables: "\<forall>c. firstTable c \<or> secondTable c"
    and first: "\<forall>c. firstTable c \<longrightarrow> servedByGodLove c"
    and second: "\<forall>c. secondTable c \<longrightarrow> servedByNeighborLove c"
  shows "\<forall>c. servedByGodLove c \<or> servedByNeighborLove c"
  using assms by metis

lemma truth_value_alone_does_not_classify_a_speakers_veracity:
  fixes attempt mistake :: "'utterance"
    and trueContent deceptive :: "'utterance \<Rightarrow> bool"
  assumes accidentalTruth: "trueContent attempt"
    and intention: "deceptive attempt"
    and falseContent: "\<not> trueContent mistake"
    and sincere: "\<not> deceptive mistake"
  shows "\<not> (\<forall>u. trueContent u \<longrightarrow> \<not> deceptive u) \<and> \<not> (\<forall>u. \<not> trueContent u \<longrightarrow> deceptive u)"
  using assms by metis

lemma an_oath_does_not_obligate_its_forbidden_performance:
  fixes wrong :: "'work"
    and sworn violatesCharity mustPerform :: "'work \<Rightarrow> bool"
  assumes oath: "sworn wrong"
    and breach: "violatesCharity wrong"
    and higherLaw: "\<forall>w. violatesCharity w \<longrightarrow> \<not> mustPerform w"
  shows "\<not> (\<forall>w. sworn w \<longrightarrow> mustPerform w)"
  using assms by metis

lemma prohibition_of_coveting_reaches_the_interior:
  fixes coveting :: "'command"
    and oldLaw targetsInterior :: "'command \<Rightarrow> bool"
  assumes decalogue: "oldLaw coveting"
    and desire: "targetsInterior coveting"
  shows "\<not> (\<forall>c. oldLaw c \<longrightarrow> \<not> targetsInterior c)"
  using assms by metis

end
