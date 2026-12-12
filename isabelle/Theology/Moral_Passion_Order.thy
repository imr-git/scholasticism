theory Moral_Passion_Order
  imports Moral_Measured_Passion
begin

fun stage :: "passion \<Rightarrow> nat" where
  "stage Love = 0" | "stage Hatred = 0" | "stage Desire = 1" | "stage Aversion = 1"
| "stage Hope = 2" | "stage Despair = 2" | "stage Fear = 3" | "stage Daring = 3"
| "stage Anger = 4" | "stage Joy = 5" | "stage Sorrow = 5"

lemma hope_between_desire_and_joy: "stage Desire < stage Hope \<and> stage Hope < stage Joy" by simp
lemma love_desire_enjoyment: "stage Love < stage Desire \<and> stage Desire < stage Joy" by simp

lemma anger_last_among_irascibles:
  assumes "faculty_of p = Irascible"
  shows "p = Anger \<or> stage p < stage Anger"
  using assms by (cases p) simp_all

datatype valence = Good | Evil
datatype presence = Present | Future

fun principal :: "valence \<Rightarrow> presence \<Rightarrow> passion" where
  "principal Good Present = Joy" | "principal Evil Present = Sorrow"
| "principal Good Future = Hope" | "principal Evil Future = Fear"

lemma principal_four:
  "(\<exists>v t. principal v t = p) \<longleftrightarrow> p = Joy \<or> p = Sorrow \<or> p = Hope \<or> p = Fear"
proof
  assume "\<exists>v t. principal v t = p"
  then obtain v t where "p = principal v t" by auto
  then show "p = Joy \<or> p = Sorrow \<or> p = Hope \<or> p = Fear" by (cases v; cases t) simp_all
next
  assume "p = Joy \<or> p = Sorrow \<or> p = Hope \<or> p = Fear"
  then show "\<exists>v t. principal v t = p" by (metis principal.simps)
qed

end
