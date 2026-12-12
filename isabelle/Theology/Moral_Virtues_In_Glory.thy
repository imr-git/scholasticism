theory Moral_Virtues_In_Glory
  imports Moral_Virtue_Comparisons
begin

lemma formal_rational_order_can_persist_without_earthly_struggle:
  fixes adheres rationalOrder mortalDanger :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "adheres blessed"
    "\<forall> x. adheres x \<longrightarrow> rationalOrder x"
    "\<not> mortalDanger blessed"
  shows "rationalOrder blessed \<and> \<not> mortalDanger blessed"
  using assms by blast

lemma intelligible_form_survives_loss_of_bodily_images:
  fixes retainedInIntellect dependsOnBody persists :: "'d \<Rightarrow> bool"
    and species image :: "'d"
  assumes "retainedInIntellect species"
    "dependsOnBody image"
    "\<forall> d. retainedInIntellect d \<longrightarrow> persists d"
    "\<forall> d. dependsOnBody d \<longrightarrow> \<not> persists d"
  shows "persists species \<and> \<not> persists image"
  using assms by blast

lemma faith_and_vision_exclude_each_other_for_the_same_object:
  fixes faith vision beatified :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and a :: "'a"
    and g :: "'o"
  assumes "beatified a g"
    "\<forall> x obj. beatified x obj \<longrightarrow> vision x obj"
    "\<forall> x obj. faith x obj \<longrightarrow> \<not> vision x obj"
  shows "\<not> faith a g"
  using assms by blast

lemma attainment_of_the_hoped_for_end_terminates_hope:
  fixes hopes possesses enjoys :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and a :: "'a"
    and g :: "'o"
  assumes "enjoys a g"
    "\<forall> x obj. enjoys x obj \<longrightarrow> possesses x obj"
    "\<forall> x obj. hopes x obj \<longrightarrow> \<not> possesses x obj"
  shows "\<not> hopes a g"
  using assms by blast

lemma a_generic_agreement_does_not_preserve_the_same_cognition:
  fixes cognition obscure :: "'c \<Rightarrow> bool"
    and faith vision :: "'c"
  assumes "cognition faith \<and> obscure faith"
    "cognition vision \<and> \<not> obscure vision"
  shows "cognition faith \<and> cognition vision \<and> faith \<noteq> vision"
  using assms by metis

lemma charity_can_be_the_same_love_under_two_conditions:
  fixes presentOnWay remainsInGlory essentiallyLacksObject lovesPossessed :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "presentOnWay charity"
    "lovesPossessed charity"
    "\<forall> h. lovesPossessed h \<longrightarrow> \<not> essentiallyLacksObject h"
    "\<forall> h. presentOnWay h \<longrightarrow> \<not> essentiallyLacksObject h \<longrightarrow> remainsInGlory h"
  shows "presentOnWay charity \<and> remainsInGlory charity"
  using assms by blast

end
