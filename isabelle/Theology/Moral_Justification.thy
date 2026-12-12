theory Moral_Justification
  imports Moral_Cause_Of_Grace
begin

lemma justification_takes_its_name_from_the_terminus_reached:
  fixes origin destination namedFor :: "'c \<Rightarrow> 's"
    and change :: "'c"
    and injustice justice :: "'s"
  assumes "origin change = injustice"
    "destination change = justice"
    "\<forall> c. namedFor c = destination c"
  shows "origin change = injustice \<and> namedFor change = justice"
  using assms by metis

lemma remission_of_guilt_requires_the_effect_of_renewed_favor:
  fixes forgiven reconciled restoredGift infusion :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "forgiven a"
    "\<forall> x. forgiven x \<longrightarrow> reconciled x"
    "\<forall> x. reconciled x \<longrightarrow> restoredGift x"
    "\<forall> x. restoredGift x \<longrightarrow> infusion x"
  shows "infusion a"
  using assms by blast

lemma a_capable_adult_is_moved_through_free_acceptance:
  fixes justified capableFree movedToJustice freeAcceptance :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "justified a"
    "capableFree a"
    "\<forall> x. justified x \<longrightarrow> movedToJustice x"
    "\<forall> x. movedToJustice x \<longrightarrow> capableFree x \<longrightarrow> freeAcceptance x"
  shows "freeAcceptance a"
  using assms by blast

lemma turning_to_god_requires_the_movement_of_faith:
  fixes adultJustified turnsToGod believes :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "adultJustified a"
    "\<forall> x. adultJustified x \<longrightarrow> turnsToGod x"
    "\<forall> x. turnsToGod x \<longrightarrow> believes x"
  shows "believes a"
  using assms by blast

lemma a_free_turning_to_justice_includes_leaving_sin:
  fixes turns leavesSin seeksJustice detests desires :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "turns a"
    "\<forall> x. turns x \<longrightarrow> leavesSin x \<and> seeksJustice x"
    "\<forall> x. leavesSin x \<longrightarrow> detests x"
    "\<forall> x. seeksJustice x \<longrightarrow> desires x"
  shows "detests a \<and> desires a"
  using assms by blast

lemma the_four_elements_follow_from_mover_recipient_and_terminus:
  fixes justification divineMotion freeMotion arrival infusion faith detestation remission :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "justification a"
    "\<forall> x. justification x \<longrightarrow> divineMotion x \<and> freeMotion x \<and> arrival x"
    "\<forall> x. divineMotion x \<longrightarrow> infusion x"
    "\<forall> x. freeMotion x \<longrightarrow> faith x \<and> detestation x"
    "\<forall> x. arrival x \<longrightarrow> remission x"
  shows "infusion a \<and> faith a \<and> detestation a \<and> remission a"
  using assms by blast

lemma an_instantaneously_disposed_recipient_can_receive_the_form_at_once:
  fixes disposedAtOnce delaysReception instantReception :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "disposedAtOnce a"
    "\<forall> x. disposedAtOnce x \<longrightarrow> \<not> delaysReception x"
    "\<forall> x. disposedAtOnce x \<longrightarrow> \<not> delaysReception x \<longrightarrow> instantReception x"
  shows "instantReception a"
  using assms by blast

datatype justification_moment = Infusion | Faith | Detestation | Remission
fun natural_order :: "justification_moment \<Rightarrow> nat" where
  "natural_order Infusion = 0" | "natural_order Faith = 1" |
  "natural_order Detestation = 2" | "natural_order Remission = 3"

lemma natural_priority_is_compatible_with_simultaneity:
  fixes t :: nat
  shows "\<exists>time_of :: justification_moment \<Rightarrow> nat. (\<forall>m. time_of m = t) \<and>
    natural_order Infusion < natural_order Faith \<and> natural_order Faith < natural_order Detestation \<and>
    natural_order Detestation < natural_order Remission"
  by (rule exI[where x="\<lambda>_. t"]) simp

lemma the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient:
  fixes exceedsDesert greaterMercy :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and justification glorification :: "'g"
  assumes "exceedsDesert justification glorification"
    "\<forall> x y. exceedsDesert x y \<longrightarrow> greaterMercy x y"
  shows "greaterMercy justification glorification"
  using assms by blast

lemma divine_agency_alone_does_not_make_every_conversion_an_extraordinary_miracle:
  fixes divinelyMoved extraordinary miraculousMode :: "'a \<Rightarrow> bool"
    and paul ordinary :: "'a"
  assumes "divinelyMoved paul \<and> divinelyMoved ordinary"
    "extraordinary paul \<and> \<not> extraordinary ordinary"
    "\<forall> x. extraordinary x \<longrightarrow> miraculousMode x"
  shows "miraculousMode paul \<and> \<not> (\<forall> x. divinelyMoved x \<longrightarrow> extraordinary x)"
  using assms by blast

end
