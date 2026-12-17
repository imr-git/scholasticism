theory Aquinas_Perfection
  imports Aquinas_Simplicity
begin

lemma first_agent_lacks_no_due_actuality:
  fixes due actualizable actual :: "'f \<Rightarrow> bool"
  assumes "(\<forall> f. due f \<longrightarrow> \<not> actual f \<longrightarrow> actualizable f)"
      "(\<forall> f. \<not> actualizable f)"
  shows "(\<forall> f. due f \<longrightarrow> actual f)"
  using assms by blast

lemma perfections_present_in_first_cause:
  fixes god :: "'e"
    and creature :: "'e \<Rightarrow> bool"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and has eminent :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> causes god x)"
      "(\<forall> a x f. causes a x \<longrightarrow> has x f \<longrightarrow> has a f \<or> eminent a f)"
  shows "(\<forall> x f. creature x \<longrightarrow> has x f \<longrightarrow> has god f \<or> eminent god f)"
  using assms by blast

lemma creature_resembles_by_analogy:
  fixes god :: "'e"
    and creature :: "'e \<Rightarrow> bool"
    and causes resembles sameGenus :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> causes god x)"
      "(\<forall> a x. causes a x \<longrightarrow> resembles x a)"
      "(\<forall> x. creature x \<longrightarrow> \<not> sameGenus x god)"
  shows "(\<forall> x. creature x \<longrightarrow> resembles x god \<and> \<not> sameGenus x god)"
  using assms by blast

lemma convertibility_of_good_and_being:
  fixes being actual perfect appetible good :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. being x \<longleftrightarrow> actual x)"
      "(\<forall> x. actual x \<longleftrightarrow> perfect x)"
      "(\<forall> x. perfect x \<longleftrightarrow> appetible x)"
      "(\<forall> x. appetible x \<longleftrightarrow> good x)"
  shows "(\<forall> x. being x \<longleftrightarrow> good x)"
  using assms by blast

lemma being_conceptually_prior:
  fixes being good :: "'e"
    and conceivedBefore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and firstConceived :: "'e \<Rightarrow> bool"
  assumes "firstConceived being"
      "good \<noteq> being"
      "(\<forall> u v. firstConceived u \<longrightarrow> v \<noteq> u \<longrightarrow> conceivedBefore u v)"
  shows "conceivedBefore being good"
  using assms by blast

lemma each_being_is_good_as_actual:
  fixes being actual perfection appetible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. being x \<longrightarrow> actual x)"
      "(\<forall> x. actual x \<longrightarrow> perfection x)"
      "(\<forall> x. perfection x \<longrightarrow> appetible x)"
  shows "(\<forall> x. being x \<longrightarrow> perfection x \<and> appetible x)"
  using assms by blast

lemma end_first_in_causing_form_first_in_effect:
  fixes endTerm action form :: "'e"
    and priorInCausing priorInEffect :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "priorInCausing endTerm action"
      "priorInCausing action form"
      "(\<forall> a b c. priorInCausing a b \<longrightarrow> priorInCausing b c \<longrightarrow> priorInCausing a c)"
      "(\<forall> a b. priorInCausing a b \<longrightarrow> priorInEffect b a)"
  shows "priorInCausing endTerm form \<and> priorInEffect form endTerm"
  using assms by blast

lemma mode_species_and_order:
  fixes good complete form measure inclination :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. good x \<longrightarrow> complete x)"
      "(\<forall> x. complete x \<longrightarrow> form x)"
      "(\<forall> x. form x \<longrightarrow> measure x)"
      "(\<forall> x. form x \<longrightarrow> inclination x)"
  shows "(\<forall> x. good x \<longrightarrow> measure x \<and> form x \<and> inclination x)"
  using assms by blast

lemma three_terminations_of_appetite:
  fixes good intermediate final sought rest :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. good x \<longrightarrow> intermediate x \<or> final x)"
      "(\<forall> x. final x \<longrightarrow> sought x \<or> rest x)"
  shows "(\<forall> x. good x \<longrightarrow> intermediate x \<or> sought x \<or> rest x)"
  using assms by blast

lemma first_cause_desired_in_its_likeness:
  fixes god :: "'e"
    and creature :: "'e \<Rightarrow> bool"
    and nurtures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completion :: "'e \<Rightarrow> 'f"
    and likeness :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and desired :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> nurtures god x)"
      "(\<forall> a x. nurtures a x \<longrightarrow> likeness (completion x) a)"
      "(\<forall> x. creature x \<longrightarrow> desired x (completion x))"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> f. desired x f \<and> likeness f god))"
  using assms by blast

lemma supreme_good_exceeds_created_modes:
  fixes god :: "'e"
    and creature :: "'e \<Rightarrow> bool"
    and good :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and communicates surpasses :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sharesGenus :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x f. creature x \<longrightarrow> good x f \<longrightarrow> communicates god x f)"
      "(\<forall> x. creature x \<longrightarrow> \<not> sharesGenus god x)"
      "(\<forall> a x f. communicates a x f \<longrightarrow> \<not> sharesGenus a x \<longrightarrow> surpasses a x f)"
  shows "(\<forall> x f. creature x \<longrightarrow> good x f \<longrightarrow> surpasses god x f)"
  using assms by blast

lemma essential_goodness_is_unique:
  fixes god :: "'e"
    and subsistentBeing essentialPowers ownEnd :: "'e \<Rightarrow> bool"
  assumes "subsistentBeing god"
      "essentialPowers god"
      "ownEnd god"
      "(\<forall> x. x \<noteq> god \<longrightarrow> \<not> subsistentBeing x)"
  shows "(\<forall> x. (subsistentBeing x \<and> essentialPowers x \<and> ownEnd x) \<longleftrightarrow> x = god)"
  using assms by blast

lemma one_source_many_intrinsic_goods:
  fixes god :: "'e"
    and creature :: "'e \<Rightarrow> bool"
    and form :: "'e \<Rightarrow> 'f"
    and exemplifies fromAgent toward :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and inherent :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> exemplifies (form x) god \<and> fromAgent (form x) god \<and> toward (form x) god)"
      "(\<forall> x. creature x \<longrightarrow> inherent (form x) x)"
  shows "(\<forall> x. creature x \<longrightarrow> (\<exists> f. inherent f x \<and> exemplifies f god \<and> fromAgent f god \<and> toward f god))"
  using assms by blast

end
