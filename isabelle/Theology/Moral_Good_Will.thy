theory Moral_Good_Will
  imports Moral_Goodness
begin

lemma object_specifies_good_or_bad_willing:
  fixes object :: "'a \<Rightarrow> 'g"
    and fromObject :: "'g \<Rightarrow> 's"
    and species :: "'a \<Rightarrow> 's"
    and x y :: "'a"
  assumes "\<forall> a. species a = fromObject (object a)"
    "species x \<noteq> species y"
  shows "object x \<noteq> object y"
  using assms by metis

lemma constant_formal_object_constant_will_goodness:
  fixes object :: "'a \<Rightarrow> 'g"
    and goodObject :: "'g \<Rightarrow> bool"
    and goodWill :: "'a \<Rightarrow> bool"
    and x y :: "'a"
  assumes "\<forall> a. goodWill a \<longleftrightarrow> goodObject (object a)"
    "object x = object y"
  shows "goodWill x \<longleftrightarrow> goodWill y"
  using assms by metis

lemma reason_presents_object_to_will:
  fixes proposed :: "'a \<Rightarrow> 'g"
    and object :: "'a \<Rightarrow> 'g"
    and goodObject :: "'g \<Rightarrow> bool"
    and goodWill :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. object x = proposed x"
    "\<forall> x. goodWill x \<longleftrightarrow> goodObject (object x)"
  shows "goodWill a \<longleftrightarrow> goodObject (proposed a)"
  using assms by metis

lemma eternal_law_as_remote_measure:
  fixes derives :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and will humanReason eternalLaw :: "'r"
  assumes "derives will humanReason"
    "derives humanReason eternalLaw"
    "\<forall> x y z. derives x y \<longrightarrow> derives y z \<longrightarrow> derives x z"
  shows "derives will eternalLaw"
  using assms by blast

lemma acting_against_erring_conscience:
  fixes appearsEvil wills illWill :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and objectivelyGood :: "'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "objectivelyGood g \<and> appearsEvil p g"
    "wills p g"
    "\<forall> x y. wills x y \<longrightarrow> appearsEvil x y \<longrightarrow> illWill x y"
  shows "objectivelyGood g \<and> illWill p g"
  using assms by blast

lemma culpable_and_inculpable_error:
  fixes ignoranceInvoluntary excusedForError blameworthy negligent :: "'a \<Rightarrow> bool"
    and mistaken careless :: "'a"
  assumes "ignoranceInvoluntary mistaken"
    "\<forall> x. ignoranceInvoluntary x \<longrightarrow> excusedForError x"
    "negligent careless"
    "\<forall> x. negligent x \<longrightarrow> blameworthy x"
    "\<forall> x. blameworthy x \<longrightarrow> \<not> excusedForError x"
  shows "excusedForError mistaken \<and> \<not> excusedForError careless"
  using assms by blast

lemma later_intention_does_not_retroactively_inform:
  fixes before givesReason :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and original later :: "'e"
  assumes "before original later"
    "\<forall> x y. givesReason x y \<longrightarrow> before x y"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "\<not> givesReason later original"
  using assms by blast

lemma intended_magnitude_does_not_ensure_execution:
  fixes intends obstructed reaches :: "'a \<Rightarrow> bool"
    and journey :: "'a"
  assumes "intends journey"
    "obstructed journey"
    "\<forall> x. obstructed x \<longrightarrow> \<not> reaches x"
  shows "\<not> (\<forall> x. intends x \<longrightarrow> reaches x)"
  using assms by blast

lemma divine_will_measures_good_will:
  fixes right conforms :: "'p \<Rightarrow> bool"
    and ordered measures :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and supreme :: "'g"
    and p :: "'p"
  assumes "\<forall> x. right x \<longrightarrow> ordered x supreme"
    "\<forall> x. ordered x supreme \<longrightarrow> measures x supreme"
    "\<forall> x. measures x supreme \<longrightarrow> conforms x"
    "right p"
  shows "conforms p"
  using assms by blast

lemma opposite_material_objects_and_right_wills:
  fixes intends :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and suitableToOffice orderedToCommon :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and upright :: "'p \<Rightarrow> bool"
    and judge family :: "'p"
    and sentence preservation :: "'g"
  assumes "intends judge sentence \<and> suitableToOffice judge sentence \<and> orderedToCommon judge sentence"
    "intends family preservation \<and> suitableToOffice family preservation \<and> orderedToCommon family preservation"
    "\<forall> p g. intends p g \<longrightarrow> suitableToOffice p g \<longrightarrow> orderedToCommon p g \<longrightarrow> upright p"
    "sentence \<noteq> preservation"
  shows "upright judge \<and> upright family \<and> sentence \<noteq> preservation"
  using assms by blast

end
