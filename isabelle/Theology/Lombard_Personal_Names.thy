theory Lombard_Personal_Names
  imports Lombard_Procession
begin

lemma divine_greatness_does_not_add_across_persons:
  fixes together singly :: "'subject"
    and greater truer :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and truthOf :: "'subject \<Rightarrow> 'subject"
  assumes measuredByTruth: "\<forall>x y. greater x y \<longrightarrow> truer x y"
    and strictTruth: "\<forall>x y. truer x y \<longrightarrow> truthOf x \<noteq> truthOf y"
    and oneTruth: "truthOf together = truthOf singly"
  shows "\<not> greater together singly"
  using assms by metis

lemma no_person_possesses_only_a_part:
  fixes properShare :: "'person \<Rightarrow> bool"
    and intrinsic :: "'perfection \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes whole: "\<forall>p a. intrinsic a \<longrightarrow> possesses p a"
    and properPart: "\<forall>p. properShare p \<longrightarrow> (\<exists>a. intrinsic a \<and> \<not> possesses p a)"
  shows "\<forall>p. \<not> properShare p"
  using assms by metis

lemma the_son_lacks_no_essential_power:
  fixes fatherHas sonHas essential :: "'power \<Rightarrow> bool"
  assumes intrinsic: "\<forall>a. fatherHas a \<longrightarrow> essential a"
    and allThings: "\<forall>a. essential a \<longrightarrow> fatherHas a \<longrightarrow> sonHas a"
  shows "\<not> (\<exists>a. fatherHas a \<and> \<not> sonHas a)"
  using assms by metis

lemma unequal_generation_would_imply_weakness_or_envy:
  fixes couldGive refuses envious equal :: "bool"
  assumes shortfall: "\<not> equal \<longrightarrow> \<not> couldGive \<or> refuses"
    and almighty: "couldGive"
    and motive: "refuses \<longrightarrow> envious"
    and good: "\<not> envious"
  shows "equal"
  using assms by metis

lemma alone_restricts_paternity_differently_from_divinity:
  fixes father son :: "'person"
    and paternal divine :: "'person \<Rightarrow> bool"
  assumes proper: "\<forall>p. paternal p \<longrightarrow> p = father"
    and distinction: "son \<noteq> father"
    and deity: "divine son"
  shows "\<not> paternal son \<and> \<not> (\<forall>p. divine p \<longrightarrow> p = father)"
  using assms by metis

lemma personal_name_does_not_transfer_with_essence:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and proper :: "'person \<Rightarrow> bool"
  assumes common: "nature son = nature father"
    and named: "proper son"
    and unique: "\<forall>p. proper p \<longrightarrow> p = son"
    and distinct: "father \<noteq> son"
  shows "\<not> (\<forall>p q. nature p = nature q \<longrightarrow> proper p \<longrightarrow> proper q)"
  using assms by metis

lemma lordship_begins_with_a_subject:
  fixes early late :: "'time"
    and subjectAt :: "'time \<Rightarrow> 'creature \<Rightarrow> bool"
    and lordAt :: "'time \<Rightarrow> bool"
  assumes noSubjects: "\<forall>c. \<not> subjectAt early c"
    and created: "\<exists>c. subjectAt late c"
    and lordship: "\<forall>t. lordAt t \<longleftrightarrow> (\<exists>c. subjectAt t c)"
  shows "\<not> lordAt early \<and> lordAt late"
  using assms by metis

lemma distinct_hypostases_do_not_count_distinct_essences:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'essence"
  assumes distinct: "father \<noteq> son"
    and one: "essence father = essence son"
  shows "\<not> (\<forall>x y. essence x = essence y \<longrightarrow> x = y)"
  using assms by metis

lemma three_names_exclude_solitude_and_a_fourth:
  fixes father son spirit :: "'person"
  assumes named: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and distinction: "father \<noteq> son"
  shows "(\<not> (\<exists>p. p = father \<and> p = son) \<and> \<not> (\<exists>p. p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> spirit))"
  using assms by metis

lemma distinguishing_properties_cannot_be_read_off_essence:
  fixes father son :: "'person"
    and essence :: "'person \<Rightarrow> 'essence"
    and mark :: "'person \<Rightarrow> 'property"
  assumes one: "essence father = essence son"
    and personal: "mark father \<noteq> mark son"
  shows "\<not> (\<exists>interpret::'essence \<Rightarrow> 'property. \<forall>p. mark p = interpret (essence p))"
  using assms by metis

lemma adopted_child_is_not_the_only_begotten:
  fixes creature word :: "'person"
    and adopted naturallyBorn :: "'person \<Rightarrow> bool"
  assumes adoption: "adopted creature"
    and distinct: "creature \<noteq> word"
    and unique: "\<forall>p. naturallyBorn p \<longrightarrow> p = word"
  shows "\<exists>p. adopted p \<and> \<not> naturallyBorn p"
  using assms by metis

lemma giver_is_the_converse_of_gift_not_of_sonship:
  fixes spirit father :: "'person"
    and giftOf giverOf sonOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes gift: "giftOf spirit father"
    and converse: "\<forall>x y. giftOf x y \<longrightarrow> giverOf y x"
    and unbegotten: "\<forall>p. \<not> sonOf father p"
  shows "giverOf father spirit \<and> \<not> sonOf father spirit"
  using assms by metis

lemma god_from_god_has_directed_personal_reference:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes common: "nature son = nature father"
    and born: "fromPerson son father"
    and unoriginate: "\<forall>p. \<not> fromPerson father p"
  shows "nature son = nature father \<and> fromPerson son father \<and> \<not> fromPerson father son"
  using assms by metis

end
