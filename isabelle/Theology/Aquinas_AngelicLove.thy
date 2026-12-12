theory Aquinas_AngelicLove
  imports Aquinas_AngelicKnowledge
begin

lemma intellectual_appetite_in_angels:
  fixes angel knowsUniversal inclinedToUniversal hasWill :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. angel x \<longrightarrow> knowsUniversal x)"
      "(\<forall> x. knowsUniversal x \<longrightarrow> inclinedToUniversal x)"
      "(\<forall> x. inclinedToUniversal x \<longrightarrow> hasWill x)"
  shows "(\<forall> x. angel x \<longrightarrow> hasWill x)"
  using assms by blast

lemma different_formal_directions_of_intellect_and_will:
  fixes intellect will :: "'e"
    and direction :: "'e \<Rightarrow> 'f"
    and receptive outward :: "'f"
  assumes "direction intellect = receptive"
      "direction will = outward"
      "receptive \<noteq> outward"
  shows "intellect \<noteq> will"
  using assms by metis

lemma universal_judgment_allows_choice_of_particular_goods:
  fixes angel :: "'e"
    and intellectual deliberatesFreely :: "'e \<Rightarrow> bool"
    and openTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "intellectual angel"
      "(\<forall> x. intellectual x \<longrightarrow> (\<exists> a b. a \<noteq> b \<and> openTo x a \<and> openTo x b))"
      "(\<forall> x a b. a \<noteq> b \<longrightarrow> openTo x a \<longrightarrow> openTo x b \<longrightarrow> deliberatesFreely x)"
  shows "deliberatesFreely angel"
  using assms by blast

lemma sensitive_divisions_do_not_divide_intellectual_appetite:
  fixes angel :: "'e"
    and sensitive :: "'f \<Rightarrow> bool"
    and belongsTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and irascibleOrConcupiscible :: "'f \<Rightarrow> bool"
  assumes "(\<forall> a. irascibleOrConcupiscible a \<longrightarrow> sensitive a)"
      "(\<forall> a. sensitive a \<longrightarrow> \<not> belongsTo a angel)"
  shows "(\<forall> a. irascibleOrConcupiscible a \<longrightarrow> \<not> belongsTo a angel)"
  using assms by blast

lemma natural_love_in_an_intellectual_nature:
  fixes angel intellectual naturalInclination naturalLove :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. angel x \<longrightarrow> intellectual x \<and> naturalInclination x)"
      "(\<forall> x. intellectual x \<longrightarrow> naturalInclination x \<longrightarrow> naturalLove x)"
  shows "(\<forall> x. angel x \<longrightarrow> naturalLove x)"
  using assms by blast

lemma natural_love_of_the_end_grounds_elective_love:
  fixes angel :: "'e"
    and chosenMeans naturalEnd :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and toward :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> m. chosenMeans angel m)"
      "(\<forall> x m. chosenMeans x m \<longrightarrow> (\<exists> e. naturalEnd x e \<and> toward m e))"
  shows "(\<exists> e m. naturalEnd angel e \<and> chosenMeans angel m \<and> toward m e)"
  using assms by blast

lemma self_love_in_natural_and_chosen_goods:
  fixes a :: "'e"
    and natural chosen goodFor :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and wants :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> g. natural g a \<longrightarrow> wants a g \<and> goodFor g a)"
      "(\<forall> g. chosen g a \<longrightarrow> wants a g \<and> goodFor g a)"
  shows "(\<forall> g. natural g a \<or> chosen g a \<longrightarrow> wants a g \<and> goodFor g a)"
  using assms by blast

lemma natural_love_by_community_of_nature:
  fixes a b :: "'e"
    and commonNature :: "'f"
    and shares :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and lovesUnder :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "shares a commonNature"
      "shares b commonNature"
      "(\<forall> x y n. shares x n \<longrightarrow> shares y n \<longrightarrow> lovesUnder x y n)"
  shows "lovesUnder a b commonNature"
  using assms by blast

lemma the_universal_good_precedes_private_good_in_natural_love:
  fixes a god :: "'e"
    and commonGood :: "'f"
    and privateGood :: "'e \<Rightarrow> 'f"
    and embracedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and belongsTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and prefers :: "'e \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "embracedBy a commonGood"
      "belongsTo commonGood god"
      "(\<forall> x g. embracedBy x g \<longrightarrow> belongsTo g god \<longrightarrow> prefers x g (privateGood x))"
  shows "prefers a commonGood (privateGood a)"
  using assms by blast

lemma angelic_being_is_received_from_god:
  fixes god :: "'e"
    and angel subsistent participated :: "'e \<Rightarrow> bool"
    and receivedFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a. angel a \<longrightarrow> a \<noteq> god)"
      "(\<forall> a. subsistent a \<longrightarrow> a = god)"
      "(\<forall> a. subsistent a \<or> participated a)"
      "(\<forall> a. participated a \<longrightarrow> receivedFrom a god)"
  shows "(\<forall> a. angel a \<longrightarrow> receivedFrom a god)"
  using assms by blast

lemma angels_are_not_beginningless:
  fixes god :: "'e"
    and angel eternal :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. eternal x \<longrightarrow> x = god)"
      "(\<forall> x. angel x \<longrightarrow> x \<noteq> god)"
  shows "(\<forall> x. angel x \<longrightarrow> \<not> eternal x)"
  using assms by blast

lemma co_creation_on_the_hypothesis_of_an_integral_whole:
  fixes angelic bodily :: "'e"
    and createdAt :: "'e \<Rightarrow> 't"
    and partOfWorld :: "'e \<Rightarrow> bool"
    and first :: "'t"
  assumes "partOfWorld angelic \<and> partOfWorld bodily"
      "(\<forall> x. partOfWorld x \<longrightarrow> createdAt x = first)"
  shows "createdAt angelic = createdAt bodily"
  using assms by metis

lemma the_highest_place_as_a_sign_of_governance:
  fixes angel :: "'e"
    and highest :: "'f"
    and presides :: "'e \<Rightarrow> bool"
    and appropriateAt :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and signOfAuthority :: "'f \<Rightarrow> bool"
  assumes "presides angel"
      "signOfAuthority highest"
      "(\<forall> a p. presides a \<longrightarrow> signOfAuthority p \<longrightarrow> appropriateAt a p)"
  shows "appropriateAt angel highest"
  using assms by blast

end
