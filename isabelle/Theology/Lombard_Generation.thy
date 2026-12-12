theory Lombard_Generation
  imports Lombard_Divine_Unity
begin

lemma generation_cannot_be_predicated_of_common_essence:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essential :: "bool"
  assumes birth: "begets father son"
    and distribution: "essential \<longrightarrow> (\<forall>p. begets p son)"
    and noSelf: "\<forall>p. \<not> begets p p"
  shows "begets father son \<and> \<not> essential"
  using assms by metis

lemma natural_sonship_preserves_the_source:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and abidesWhole :: "'person \<Rightarrow> bool"
    and naturalSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing materialBirth :: "'person \<Rightarrow> bool"
  assumes homogeneous: "nature son = nature father"
    and remains: "abidesWhole father"
    and source: "naturalSource father son"
    and origin: "\<forall>x. fromNothing x \<longrightarrow> (\<forall>p. \<not> naturalSource p x)"
    and partition: "materialBirth son \<longrightarrow> \<not> abidesWhole father"
  shows "nature son = nature father \<and> \<not> fromNothing son \<and> \<not> materialBirth son"
  using assms by metis

lemma willing_is_present_without_deliberative_priority:
  fixes wills existsSon generates :: "'time \<Rightarrow> bool"
    and priorDecree :: "bool"
  assumes alwaysSon: "\<forall>t. existsSon t"
    and willingFather: "\<forall>t. generates t \<longrightarrow> wills t"
    and priority: "priorDecree \<longrightarrow> (\<exists>t. wills t \<and> \<not> existsSon t)"
  shows "(\<forall>t. generates t \<longrightarrow> wills t) \<and> \<not> priorDecree"
  using assms by metis

lemma knowledge_and_will_have_distinct_object_ranges:
  fixes evil :: "'object"
    and knows wills good :: "'object \<Rightarrow> bool"
  assumes known: "knows evil"
    and defective: "\<not> good evil"
    and approved: "\<forall>x. wills x \<longrightarrow> good x"
  shows "\<exists>x. knows x \<and> \<not> wills x"
  using assms by metis

lemma son_has_no_possible_offspring_in_the_trinity:
  fixes father son spirit :: "'person"
    and mightBeget :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes eternalNames: "\<forall>p. mightBeget son p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    and unbornFather: "\<forall>p. \<not> mightBeget p father"
    and noSelf: "\<forall>p. \<not> mightBeget p p"
    and unbornSpirit: "\<forall>p. \<not> mightBeget p spirit"
  shows "\<not> (\<exists>p. mightBeget son p)"
  using assms by metis

lemma same_power_with_distinct_personal_roles:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and power :: "'nature \<Rightarrow> 'power"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "begets father son"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and noSelf: "\<forall>p. \<not> begets p p"
  shows "power (nature father) = power (nature son) \<and> father \<noteq> son"
  using assms by metis

lemma immutable_being_has_no_separable_accident:
  fixes has :: "'time \<Rightarrow> 'quality \<Rightarrow> bool"
    and separable :: "'quality \<Rightarrow> bool"
  assumes stable: "\<forall>t u q. has t q \<longrightarrow> has u q"
    and separation: "\<forall>q. separable q \<longrightarrow> (\<exists>t u. has t q \<and> \<not> has u q)"
  shows "\<forall>q. \<not> separable q"
  using assms by metis

lemma essential_names_agree_despite_plurality:
  fixes wisdom life :: "'name"
    and denotes :: "'name \<Rightarrow> 'reality"
    and god :: "'reality"
    and essential :: "'name \<Rightarrow> bool"
  assumes distinctNames: "wisdom \<noteq> life"
    and wise: "essential wisdom"
    and livingBeing: "essential life"
    and simplicity: "\<forall>n. essential n \<longrightarrow> denotes n = god"
  shows "wisdom \<noteq> life \<and> denotes wisdom = denotes life"
  using assms by metis

lemma eternal_father_requires_a_coeternal_son:
  fixes son :: "'person"
    and isFather :: "'time \<Rightarrow> bool"
    and begotten :: "'time \<Rightarrow> 'person \<Rightarrow> bool"
  assumes eternalFather: "\<forall>t. isFather t"
    and relative: "\<forall>t. isFather t \<longrightarrow> (\<exists>p. begotten t p)"
    and onlyBegotten: "\<forall>t p. begotten t p \<longrightarrow> p = son"
  shows "\<forall>t. begotten t son"
  using assms by metis

lemma eternal_generation_excludes_an_unfinished_birth:
  fixes isSon born :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. isSon t"
    and sonship: "\<forall>t. isSon t \<longrightarrow> born t"
  shows "(\<forall>t. born t) \<and> \<not> (\<exists>t. \<not> born t)"
  using assms by metis

lemma charity_is_common_and_also_a_personal_name:
  fixes father spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and charity :: "'nature \<Rightarrow> bool"
    and properLove :: "'person \<Rightarrow> bool"
  assumes common: "nature father = nature spirit"
    and isLove: "charity (nature spirit)"
    and communion: "properLove spirit"
    and distinct: "father \<noteq> spirit"
    and proper: "\<forall>p. properLove p \<longrightarrow> p = spirit"
  shows "charity (nature father) \<and> charity (nature spirit) \<and> properLove spirit \<and> \<not> properLove father"
  using assms by metis

end
