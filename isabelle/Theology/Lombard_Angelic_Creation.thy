theory Lombard_Angelic_Creation
  imports Lombard_Providence
begin

lemma angel_and_matter_have_no_precreation_interval:
  fixes first angelBeginning materialBeginning :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes beginning: "\<forall>t. \<not> earlier t first"
    and spiritual: "angelBeginning = first"
    and corporeal: "materialBeginning = first"
  shows "angelBeginning = materialBeginning \<and> (\<forall>t. \<not> earlier t angelBeginning \<and> \<not> earlier t materialBeginning)"
  using assms by metis

lemma lucifers_aspiration_is_not_return_to_his_place:
  fixes place equality :: "'end"
    and alreadyHas :: "'end \<Rightarrow> bool"
  assumes dwelling: "alreadyHas place"
    and creature: "\<not> alreadyHas equality"
  shows "equality \<noteq> place"
  using assms by metis

lemma angelic_innocence_precedes_exercised_virtue:
  fixes a :: "'angel"
    and vicious innocent exercises activelyJust lovesNaturally :: "'angel \<Rightarrow> bool"
  assumes withoutVice: "\<not> vicious a"
    and innocence: "\<forall>p. \<not> vicious p \<longrightarrow> innocent p"
    and exercise: "\<forall>p. activelyJust p \<longrightarrow> exercises p"
    and unexercised: "\<not> exercises a"
    and naturalLove: "lovesNaturally a"
  shows "innocent a \<and> \<not> activelyJust a \<and> lovesNaturally a"
  using assms by metis

lemma innocence_excludes_the_fallen_angels_foreseeing_their_fall:
  fixes foresees frustrated acquiesces miserable guilty :: "bool"
  assumes alternatives: "foresees \<longrightarrow> frustrated \<or> acquiesces"
    and unhappy: "frustrated \<longrightarrow> miserable"
    and fault: "acquiesces \<longrightarrow> guilty"
    and prePunishment: "\<not> miserable"
    and innocent: "\<not> guilty"
  shows "\<not> foresees"
  using assms by metis

lemma standing_and_meritorious_advance_have_different_conditions:
  fixes initial :: "'stage"
    and canStand canAdvance hasGrace deservesGrace :: "'stage \<Rightarrow> bool"
  assumes creation: "canStand initial"
    and beforeGrace: "\<not> hasGrace initial"
    and aid: "\<forall>s. canAdvance s \<longrightarrow> hasGrace s"
    and merit: "\<forall>s. deservesGrace s \<longrightarrow> canAdvance s"
  shows "canStand initial \<and> \<not> canAdvance initial \<and> \<not> deservesGrace initial"
  using assms by metis

lemma grade_does_not_decide_angelic_perseverance:
  fixes standing fallen :: "'angel"
    and grade :: "'angel \<Rightarrow> 'grade"
    and perseveres :: "'angel \<Rightarrow> bool"
  assumes sameRank: "grade standing = grade fallen"
    and remained: "perseveres standing"
    and fell: "\<not> perseveres fallen"
  shows "\<not> (\<forall>p q. grade p = grade q \<longrightarrow> perseveres p \<longrightarrow> perseveres q)"
  using assms by metis

lemma defeated_tempter_lacks_a_further_attempt_conditionally:
  fixes defeated permission temptsAgain :: "'angel \<Rightarrow> bool"
  assumes loss: "\<forall>a. defeated a \<longrightarrow> \<not> permission a"
    and authority: "\<forall>a. temptsAgain a \<longrightarrow> permission a"
  shows "\<forall>a. defeated a \<longrightarrow> \<not> temptsAgain a"
  using assms by metis

lemma confirmed_liberty_outlasts_the_possibility_of_sin:
  fixes a :: "'angel"
    and confirmed willing free canSin :: "'angel \<Rightarrow> bool"
  assumes grace: "confirmed a"
    and voluntary: "willing a"
    and liberty: "\<forall>p. willing p \<longrightarrow> free p"
    and stability: "\<forall>p. confirmed p \<longrightarrow> \<not> canSin p"
  shows "free a \<and> \<not> (\<forall>p. free p \<longrightarrow> canSin p)"
  using assms by metis

lemma seed_mediation_is_not_creation_from_nothing:
  fixes sign :: "'act"
    and uses :: "'act \<Rightarrow> 'seed \<Rightarrow> bool"
    and createsFromNothing :: "'act \<Rightarrow> bool"
  assumes seed: "\<exists>s. uses sign s"
    and creation: "\<forall>a. createsFromNothing a \<longrightarrow> (\<forall>s. \<not> uses a s)"
  shows "\<not> createsFromNothing sign"
  using assms by metis

lemma visible_form_is_distinct_from_divine_essence:
  fixes form god :: "'reality"
    and visible mutable :: "'reality \<Rightarrow> bool"
  assumes appearance: "visible form"
    and sensible: "\<forall>x. visible x \<longrightarrow> mutable x"
    and immutable: "\<not> mutable god"
  shows "form \<noteq> god \<and> \<not> visible god"
  using assms by metis

lemma natural_fitness_precedes_the_gracious_order:
  fixes initial :: "'stage"
    and suited commonGift orderEstablished :: "'stage \<Rightarrow> bool"
  assumes nature: "suited initial"
    and beforeGrace: "\<not> commonGift initial"
    and constitution: "\<forall>s. orderEstablished s \<longrightarrow> commonGift s"
  shows "suited initial \<and> \<not> orderEstablished initial"
  using assms by metis

end
