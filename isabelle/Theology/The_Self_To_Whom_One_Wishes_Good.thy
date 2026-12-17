theory The_Self_To_Whom_One_Wishes_Good
  imports Moral_Hatred
begin

lemma an_act_harmful_to_oneself_can_coexist_with_self_love_and_exclude_direct_self_hatred:
  assumes choice: "seeks p act" and appetite: "\<forall>x y. seeks x y \<longrightarrow> goodAsSeen x y"
    and injury: "harmful p act" and effect: "\<forall>x y. seeks x y \<longrightarrow> harmful x y \<longrightarrow> incidental x y"
    and benevolence: "\<And>x y. seeks x y \<Longrightarrow> goodAsSeen x y \<Longrightarrow> selfLove x"
    and direct: "\<And>x. directHate x \<Longrightarrow> \<exists>y. seeks x y \<and> \<not> goodAsSeen x y"
  shows "selfLove p \<and> incidental p act \<and> \<not> directHate p"
proof -
  have "goodAsSeen p act \<and> incidental p act"
    by (rule apparent_good_and_accidental_self_harm[OF choice appetite injury effect])
  with choice benevolence appetite direct show ?thesis by blast
qed

lemma favoring_the_supposed_principal_part_can_injure_the_actual_principal_part:
  assumes "takenAsSelf = sensitive" "principal = rational" "fits g sensitive"
    "injures g rational" "\<And>x r. injures x r \<Longrightarrow> \<not> fits x r"
  shows "fits g takenAsSelf \<and> injures g principal \<and> takenAsSelf \<noteq> principal"
  using assms by auto

lemma the_miser_can_be_odious_to_every_other_person_without_hating_himself:
  shows "\<exists>(miser :: bool \<Rightarrow> bool) (hates :: bool \<Rightarrow> bool \<Rightarrow> bool).
    miser True \<and> (\<exists>p. hates p True) \<and>
    (\<forall>p q. miser q \<longrightarrow> p \<noteq> q \<longrightarrow> hates p q) \<and> \<not> hates True True"
  by (rule exI[of _ "\<lambda>p. p = True"], rule exI[of _ "\<lambda>p q. p \<noteq> q \<and> q = True"]) auto

lemma one_can_love_the_bearer_and_hate_a_condition_of_that_bearer:
  assumes "loves patient" "\<And>x. loves x \<Longrightarrow> \<not> hates x" "threatensHealth illness patient"
    "\<And>c p. threatensHealth c p \<Longrightarrow> loves p \<Longrightarrow> hates c"
  shows "hates illness \<and> \<not> hates patient \<and> illness \<noteq> patient"
  using assms by blast

end
