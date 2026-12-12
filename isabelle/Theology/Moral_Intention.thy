theory Moral_Intention
  imports Moral_Fruition
begin

lemma intention_belongs_to_directing_will:
  fixes serves :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and principallyIntends :: "'f \<Rightarrow> bool"
    and will faculty :: "'f"
  assumes "\<forall> f. f = will \<or> serves f will"
    "\<forall> f g. principallyIntends f \<longrightarrow> \<not> serves f g"
    "principallyIntends faculty"
  shows "faculty = will"
  using assms by blast

lemma intermediate_end_can_be_intended:
  fixes leg :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and intendable :: "'g \<Rightarrow> bool"
    and start middle finish :: "'g"
  assumes "leg start middle"
    "leg middle finish"
    "\<forall> x y. leg x y \<longrightarrow> intendable y"
    "middle \<noteq> finish"
  shows "intendable middle \<and> intendable finish \<and> middle \<noteq> finish"
  using assms by blast

lemma simultaneous_intentions:
  fixes intends :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and aimsThrough :: "'act \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and treatment :: "'act"
    and preparation health :: "'g"
  assumes "aimsThrough treatment preparation health"
    "\<forall> a x y. aimsThrough a x y \<longrightarrow> intends a x"
    "\<forall> a x y. aimsThrough a x y \<longrightarrow> intends a y"
    "preparation \<noteq> health"
  shows "\<exists> x y. x \<noteq> y \<and> intends treatment x \<and> intends treatment y"
  using assms by blast

lemma one_movement_toward_means_under_end:
  fixes willingFor :: "'act \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and bearsOn :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and willing :: "'act"
    and medicine health :: "'g"
  assumes "willingFor willing medicine health"
    "\<forall> a x y. willingFor a x y \<longrightarrow> bearsOn a x"
    "\<forall> a x y. willingFor a x y \<longrightarrow> bearsOn a y"
  shows "\<exists> a. bearsOn a medicine \<and> bearsOn a health"
  using assms by blast

lemma animal_intends_as_moved:
  fixes beast byInstinct directed principallyIntends orders rational :: "'p \<Rightarrow> bool"
    and b :: "'p"
  assumes "beast b"
    "\<forall> x. beast x \<longrightarrow> byInstinct x"
    "\<forall> x. byInstinct x \<longrightarrow> directed x"
    "\<forall> x. principallyIntends x \<longrightarrow> orders x"
    "\<forall> x. orders x \<longrightarrow> rational x"
    "\<forall> x. beast x \<longrightarrow> \<not> rational x"
  shows "directed b \<and> \<not> principallyIntends b"
  using assms by blast

end
