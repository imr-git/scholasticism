theory Lombard_Faith_And_Charity
  imports Lombard_Passion_And_Redemption
begin

lemma separation_at_death_does_not_break_personal_union:
  fixes soul body :: "'constituent"
    and unitedToWord :: "'constituent \<Rightarrow> bool"
    and joined :: "'constituent \<Rightarrow> 'constituent \<Rightarrow> bool"
  assumes abidingSoul: "unitedToWord soul"
    and abidingFlesh: "unitedToWord body"
    and death: "\<not> joined soul body"
  shows "\<not> (\<forall>x y. unitedToWord x \<longrightarrow> unitedToWord y \<longrightarrow> joined x y)"
  using assms by metis

lemma whole_person_present_without_every_human_constituent:
  fixes whereBodyIsAbsent :: "'place"
    and wholePerson bodyPresent :: "'place \<Rightarrow> bool"
  assumes personEverywhere: "\<forall>p. wholePerson p"
    and bodyLimited: "\<not> bodyPresent whereBodyIsAbsent"
  shows "\<not> (\<forall>p. wholePerson p \<longrightarrow> bodyPresent p)"
  using assms by metis

lemma unformed_assent_can_lack_faith_working_by_love:
  fixes subject :: "'believer"
    and assents loves formedFaith :: "'believer \<Rightarrow> bool"
  assumes belief: "assents subject"
    and noCharity: "\<not> loves subject"
    and form: "\<forall>p. formedFaith p \<longrightarrow> loves p"
  shows "\<exists>p. assents p \<and> \<not> formedFaith p"
  using assms by metis

lemma one_object_of_faith_can_have_distinct_believers:
  fixes first second :: "'believer"
    and creed :: "'content"
    and believes :: "'believer \<Rightarrow> 'content \<Rightarrow> bool"
  assumes distinct: "first \<noteq> second"
    and firstFaith: "believes first creed"
    and secondFaith: "believes second creed"
  shows "\<not> (\<forall>x y c. believes x c \<longrightarrow> believes y c \<longrightarrow> x = y)"
  using assms by metis

lemma peter_sees_death_and_believes_the_identity_of_the_dying:
  fixes death divineIdentity :: "'content"
    and seen believed :: "'content \<Rightarrow> bool"
  assumes eyes: "seen death"
    and faith: "believed divineIdentity"
    and hidden: "\<not> seen divineIdentity"
  shows "death \<noteq> divineIdentity \<and> believed divineIdentity"
  using assms by metis

lemma veiled_faith_need_not_articulate_every_article:
  fixes article :: "'article"
    and teacherAffirms implicitlyBelieves explicitlyKnows :: "'article \<Rightarrow> bool"
  assumes teaching: "teacherAffirms article"
    and trust: "\<forall>a. teacherAffirms a \<longrightarrow> implicitlyBelieves a"
    and simpleBeliever: "\<not> explicitlyKnows article"
  shows "\<exists>a. implicitlyBelieves a \<and> \<not> explicitlyKnows a"
  using assms by metis

lemma past_passion_is_believed_without_being_hoped_as_future:
  fixes passion beatitude :: "'object"
    and believed future possessed hoped :: "'object \<Rightarrow> bool"
  assumes faith: "believed passion"
    and pastPassion: "\<not> future passion"
    and vision: "possessed beatitude"
    and anticipation: "\<forall>x. hoped x \<longrightarrow> future x \<and> \<not> possessed x"
  shows "(believed passion \<and> \<not> hoped passion) \<and> \<not> hoped beatitude"
  using assms by metis

lemma neighbor_loved_for_god_presupposes_love_of_god:
  fixes lovesNeighborInCharity refersLoveToGod lovesGod :: "'agent \<Rightarrow> bool"
  assumes ordering: "\<forall>p. lovesNeighborInCharity p \<longrightarrow> refersLoveToGod p"
    and finalEnd: "\<forall>p. refersLoveToGod p \<longrightarrow> lovesGod p"
  shows "\<forall>p. lovesNeighborInCharity p \<longrightarrow> lovesGod p"
  using assms by metis

lemma angelic_mercy_satisfies_the_neighbor_relation:
  fixes angel human :: "'subject"
    and assists neighborOf :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and needsAid :: "'subject \<Rightarrow> bool"
  assumes ministry: "assists angel human"
    and mercy: "\<forall>p q. assists p q \<longrightarrow> neighborOf p q"
    and angelicState: "\<not> needsAid angel"
  shows "neighborOf angel human \<and> \<not> (\<forall>p q. neighborOf p q \<longrightarrow> needsAid p)"
  using assms by metis

lemma universal_charity_need_not_mean_universal_distribution:
  fixes distant :: "'neighbor"
    and owedLove receivesThisAid :: "'neighbor \<Rightarrow> bool"
  assumes scope: "\<forall>p. owedLove p"
    and limited: "\<not> receivesThisAid distant"
  shows "\<not> (\<forall>p. owedLove p \<longrightarrow> receivesThisAid p)"
  using assms by metis

lemma loving_friends_and_enemies_strictly_extends_the_scope:
  fixes enemy :: "'neighbor"
    and isFriend isEnemy :: "'neighbor \<Rightarrow> bool"
  assumes hostility: "isEnemy enemy"
    and outside: "\<not> isFriend enemy"
  shows "(\<forall>p. isFriend p \<longrightarrow> isFriend p \<or> isEnemy p) \<and> (\<exists>p. (isFriend p \<or> isEnemy p) \<and> \<not> isFriend p)"
  using assms by metis

end
