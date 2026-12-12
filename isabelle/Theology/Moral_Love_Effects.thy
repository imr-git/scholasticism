theory Moral_Love_Effects
  imports Moral_Love_Causes
begin

lemma affective_union_and_sought_presence:
  fixes loves affectivelyUnited absent desiresPresence seeksPresence :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and p q :: "'p"
  assumes "loves p q"
    "absent p q"
    "\<forall> x y. loves x y \<longrightarrow> affectivelyUnited x y"
    "\<forall> x y. affectivelyUnited x y \<longrightarrow> absent x y \<longrightarrow> desiresPresence x y"
    "\<forall> x y. desiresPresence x y \<longrightarrow> seeksPresence x y"
  shows "affectivelyUnited p q \<and> seeksPresence p q"
  using assms by blast

lemma friend_goods_are_treated_as_ones_own:
  fixes friend anotherSelf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and possesses caresFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p q :: "'p"
    and g :: "'g"
  assumes "friend p q"
    "possesses q g"
    "\<forall> x y. friend x y \<longrightarrow> anotherSelf x y"
    "\<forall> x y z. anotherSelf x y \<longrightarrow> possesses y z \<longrightarrow> caresFor x z"
  shows "caresFor p g"
  using assms by blast

lemma friendship_goes_beyond_self_interest:
  fixes wishesFor seeksOnlyForSelf :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and p q :: "'p"
    and good :: "'g"
  assumes "wishesFor p good q"
    "p \<noteq> q"
    "\<forall> x g y. seeksOnlyForSelf x g y \<longrightarrow> wishesFor x g y \<longrightarrow> x = y"
  shows "\<not> seeksOnlyForSelf p good q"
  using assms by blast

lemma zeal_for_a_friend_resists_what_harms_them:
  fixes ardentlyWillsFor :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and movesStrongly :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and harms :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and resists :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and lover friend :: "'p"
    and good :: "'g"
    and obstruction :: "'e"
  assumes "ardentlyWillsFor lover good friend"
    "harms obstruction good"
    "\<forall> x g y. ardentlyWillsFor x g y \<longrightarrow> movesStrongly x g"
    "\<forall> x g e. movesStrongly x g \<longrightarrow> harms e g \<longrightarrow> resists x e"
  shows "\<exists> g. harms obstruction g \<and> resists lover obstruction"
  using assms by blast

lemma love_perfects_or_injures_by_its_object:
  fixes loves fitting adapted improves harms :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g h :: "'g"
  assumes "loves p g \<and> fitting p g"
    "loves p h \<and> \<not> fitting p h"
    "\<forall> x y. loves x y \<longrightarrow> adapted x y"
    "\<forall> x y. adapted x y \<longrightarrow> fitting x y \<longrightarrow> improves x y"
    "\<forall> x y. adapted x y \<longrightarrow> \<not> fitting x y \<longrightarrow> harms x y"
  shows "improves p g \<and> harms p h"
  using assms by blast

lemma all_agency_has_a_loved_end:
  fixes acts :: "'p \<Rightarrow> 'act \<Rightarrow> bool"
    and forEnd :: "'p \<Rightarrow> 'act \<Rightarrow> 'g \<Rightarrow> bool"
    and loved :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and a :: "'act"
  assumes "acts p a"
    "\<forall> x y. acts x y \<longrightarrow> (\<exists> g. forEnd x y g)"
    "\<forall> x y g. forEnd x y g \<longrightarrow> loved x g"
  shows "\<exists> g. forEnd p a g \<and> loved p g"
  using assms by blast

end
