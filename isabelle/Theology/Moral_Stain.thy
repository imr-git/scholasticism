theory Moral_Stain
  imports Moral_Wounds
begin

lemma disordered_attachment_explains_the_metaphor_of_stain:
  fixes adheresAgainstRule losesSplendor stained :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "adheresAgainstRule a"
    "\<forall> x. adheresAgainstRule x \<longrightarrow> losesSplendor x"
    "\<forall> x. losesSplendor x \<longrightarrow> stained x"
  shows "stained a"
  using assms by blast

datatype orientation = Toward | Away
datatype moral_change = Depart | Cease | ReturnToGood
fun after_change :: "orientation \<Rightarrow> moral_change \<Rightarrow> orientation" where
  "after_change p Depart = Away"
| "after_change p Cease = p"
| "after_change p ReturnToGood = Toward"

lemma cessation_and_return_differ:
  "after_change (after_change Toward Depart) Cease = Away \<and>
    after_change (after_change Toward Depart) ReturnToGood = Toward"
  by simp

end
