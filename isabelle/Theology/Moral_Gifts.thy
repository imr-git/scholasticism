theory Moral_Gifts
  imports Moral_Virtues_In_Glory
begin

lemma distinct_movers_explain_the_distinction_of_gifts:
  fixes mover :: "'h \<Rightarrow> 'p"
    and gift virtue :: "'h"
    and spirit reason :: "'p"
  assumes "mover gift = spirit"
    "mover virtue = reason"
    "spirit \<noteq> reason"
  shows "gift \<noteq> virtue"
  using assms by metis

lemma divine_leading_requires_receptivity_to_the_spirit:
  fixes inherits led receptive :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "inherits a"
    "\<forall> x. inherits x \<longrightarrow> led x"
    "\<forall> x. led x \<longrightarrow> receptive x"
  shows "receptive a"
  using assms by blast

lemma the_gifts_are_stable_dispositions:
  fixes gift lastingReadiness habit :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "gift h"
    "\<forall> x. gift x \<longrightarrow> lastingReadiness x"
    "\<forall> x. lastingReadiness x \<longrightarrow> habit x"
  shows "habit h"
  using assms by blast

datatype gift_kind = UnderstandingGift | CounselGift | WisdomGift | KnowledgeGift |
  PietyGift | FortitudeGift | FearGift
datatype gift_office = SpeculativeApprehension | PracticalInquiry | SpeculativeJudgment |
  PracticalJudgment | DutyToOthers | FirmnessInDanger | RestraintOfDesire
fun gift_for :: "gift_office \<Rightarrow> gift_kind" where
  "gift_for SpeculativeApprehension = UnderstandingGift"
| "gift_for PracticalInquiry = CounselGift"
| "gift_for SpeculativeJudgment = WisdomGift"
| "gift_for PracticalJudgment = KnowledgeGift"
| "gift_for DutyToOthers = PietyGift"
| "gift_for FirmnessInDanger = FortitudeGift"
| "gift_for RestraintOfDesire = FearGift"

lemma seven_gifts_have_distinct_offices:
  assumes "gift_for x = gift_for y"
  shows "x = y"
  using assms by (cases x; cases y; simp)

lemma gifts_are_connected_through_charity:
  fixes hasGift :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and charity indwelling :: "'a \<Rightarrow> bool"
    and a :: "'a"
    and g :: "'g"
  assumes "hasGift a g"
    "\<forall> x u. hasGift x u \<longrightarrow> charity x"
    "\<forall> x. charity x \<longrightarrow> indwelling x"
    "\<forall> x u. indwelling x \<longrightarrow> hasGift x u"
  shows "\<forall> u. hasGift a u"
  using assms by blast

lemma the_essence_of_a_gift_remains_in_glory:
  fixes subjectToGod followsSpirit earthlyMaterial :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "subjectToGod blessed"
    "\<forall> x. subjectToGod x \<longrightarrow> followsSpirit x"
    "\<not> earthlyMaterial blessed"
  shows "followsSpirit blessed \<and> \<not> earthlyMaterial blessed"
  using assms by blast

lemma ranking_by_difficulty_can_reverse_ranking_by_office:
  fixes higherOffice harderMatter :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and piety fortitude :: "'g"
  assumes "higherOffice piety fortitude"
    "harderMatter fortitude piety"
    "\<forall> x y. harderMatter x y \<longrightarrow> \<not> harderMatter y x"
  shows "\<not> (\<forall> x y. higherOffice x y \<longrightarrow> harderMatter x y)"
  using assms by blast

lemma gifts_are_intermediate_in_two_comparisons:
  fixes unitesToMover fitsHigherMover followsReason :: "'h \<Rightarrow> bool"
    and superior :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and theology gift acquired :: "'h"
  assumes "unitesToMover theology"
    "fitsHigherMover gift"
    "followsReason acquired"
    "\<forall> x y. unitesToMover x \<longrightarrow> fitsHigherMover y \<longrightarrow> superior x y"
    "\<forall> x y. fitsHigherMover x \<longrightarrow> followsReason y \<longrightarrow> superior x y"
  shows "superior theology gift \<and> superior gift acquired"
  using assms by blast

end
