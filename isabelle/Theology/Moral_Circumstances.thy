theory Moral_Circumstances
  imports Moral_Voluntary
begin

lemma circumstances_as_accidents:
  fixes circumstance touches essential accident :: "'c \<Rightarrow> 'act \<Rightarrow> bool"
    and a :: "'act"
    and c :: "'c"
  assumes "\<forall> x y. circumstance x y \<longrightarrow> touches x y \<and> \<not> essential x y"
    "\<forall> x y. touches x y \<longrightarrow> \<not> essential x y \<longrightarrow> accident x y"
    "circumstance c a"
  shows "accident c a"
  using assms by blast

lemma circumstances_relevant_to_theology:
  fixes determinesProportion affectsEndJudgment relevant :: "'c \<Rightarrow> bool"
    and circumstance :: "'c"
  assumes "determinesProportion circumstance"
    "\<forall> x. determinesProportion x \<longrightarrow> affectsEndJudgment x"
    "\<forall> x. affectsEndJudgment x \<longrightarrow> relevant x"
  shows "relevant circumstance"
  using assms by blast

datatype circumstance = Who | Result | WhereAt | Instruments | Why | Manner | WhenAt | AboutWhat
datatype bearing = Action | Cause | Effect

fun bearing_of :: "circumstance \<Rightarrow> bearing" where
  "bearing_of Who = Cause"
| "bearing_of Result = Effect"
| "bearing_of WhereAt = Action"
| "bearing_of Instruments = Cause"
| "bearing_of Why = Cause"
| "bearing_of Manner = Action"
| "bearing_of WhenAt = Action"
| "bearing_of AboutWhat = Cause"

lemma effect_or_action:
  "(bearing_of c = Effect \<longleftrightarrow> c = Result) \<and>
   (bearing_of c = Action \<longleftrightarrow> c = WhereAt \<or> c = Manner \<or> c = WhenAt)"
  by (cases c) simp_all

lemma priority_of_the_final_circumstance:
  fixes bearsOn :: "'c \<Rightarrow> 'g \<Rightarrow> bool"
    and movesWill :: "'g \<Rightarrow> bool"
    and specifiesHuman :: "'c \<Rightarrow> bool"
    and why :: "'c"
    and endGood :: "'g"
  assumes "bearsOn why endGood"
    "movesWill endGood"
    "\<forall> c g. bearsOn c g \<longrightarrow> movesWill g \<longrightarrow> specifiesHuman c"
  shows "specifiesHuman why"
  using assms by blast

end
