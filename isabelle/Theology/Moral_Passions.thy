theory Moral_Passions
  imports Moral_Passivity
begin

datatype passion = Love | Hatred | Desire | Aversion | Joy | Sorrow | Hope | Despair | Fear | Daring | Anger
datatype faculty = Concupiscible | Irascible
datatype object_aspect = SimpleGood | SimpleEvil | ArduousGood | ArduousEvil

fun passion_object :: "passion \<Rightarrow> object_aspect" where
  "passion_object Love = SimpleGood" | "passion_object Desire = SimpleGood" | "passion_object Joy = SimpleGood"
| "passion_object Hatred = SimpleEvil" | "passion_object Aversion = SimpleEvil" | "passion_object Sorrow = SimpleEvil"
| "passion_object Hope = ArduousGood" | "passion_object Despair = ArduousGood"
| "passion_object Fear = ArduousEvil" | "passion_object Daring = ArduousEvil" | "passion_object Anger = ArduousEvil"

fun faculty_of :: "passion \<Rightarrow> faculty" where
  "faculty_of Love = Concupiscible" | "faculty_of Hatred = Concupiscible"
| "faculty_of Desire = Concupiscible" | "faculty_of Aversion = Concupiscible"
| "faculty_of Joy = Concupiscible" | "faculty_of Sorrow = Concupiscible"
| "faculty_of Hope = Irascible" | "faculty_of Despair = Irascible"
| "faculty_of Fear = Irascible" | "faculty_of Daring = Irascible" | "faculty_of Anger = Irascible"

fun paired :: "passion \<Rightarrow> passion option" where
  "paired Love = Some Hatred" | "paired Hatred = Some Love"
| "paired Desire = Some Aversion" | "paired Aversion = Some Desire"
| "paired Joy = Some Sorrow" | "paired Sorrow = Some Joy"
| "paired Hope = Some Despair" | "paired Despair = Some Hope"
| "paired Fear = Some Daring" | "paired Daring = Some Fear"
| "paired Anger = None"

lemma irascible_iff_arduous:
  "faculty_of p = Irascible \<longleftrightarrow> passion_object p = ArduousGood \<or> passion_object p = ArduousEvil"
  by (cases p) simp_all

lemma paired_objects:
  assumes "paired p = Some q"
  shows "(faculty_of p = Concupiscible \<longrightarrow> passion_object p \<noteq> passion_object q) \<and>
    (faculty_of p = Irascible \<longrightarrow> passion_object p = passion_object q)"
  using assms by (cases p) auto

lemma anger_has_no_paired_contrary: "paired p = None \<longleftrightarrow> p = Anger"
  by (cases p) simp_all

definition concupiscible_kinds where "concupiscible_kinds = [Love, Hatred, Desire, Aversion, Joy, Sorrow]"
definition irascible_kinds where "irascible_kinds = [Hope, Despair, Fear, Daring, Anger]"

lemma eleven_kinds:
  "length concupiscible_kinds = 6 \<and> length irascible_kinds = 5 \<and>
    (\<forall>p. p \<in> set concupiscible_kinds \<longleftrightarrow> p \<notin> set irascible_kinds) \<and>
    (\<forall>p. p \<in> set concupiscible_kinds \<or> p \<in> set irascible_kinds)"
  unfolding irascible_kinds_def concupiscible_kinds_def
  by (auto; metis passion.exhaust)

end
