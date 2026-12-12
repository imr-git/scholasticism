theory Hidden_Gifts_The_Measure_Of_Public_Conduct_And_The_Form_Of_Humility_Disputed
  imports Involuntary_Humiliation_The_Chosen_Good_And_The_Hope_Of_Assistance_Disputed
begin

lemma the_reservation_of_divine_worship_excludes_human_reverence_only_if_all_reverence_has_the_same_object_and_mode:
  fixes receivesReverence receivesLatria :: "'p \<Rightarrow> bool"
    and neighbor god :: "'p"
  assumes "receivesReverence neighbor"
    "\<forall> p. receivesLatria p \<longrightarrow> p = god"
    "neighbor \<noteq> god"
  shows "receivesReverence neighbor \<and> \<not> receivesLatria neighbor"
  using assms by blast

lemma a_preeminent_office_is_compatible_with_another_persons_having_a_good_its_holder_lacks:
  fixes hasGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and official neighbor :: "'p"
    and hidden evident :: "'g"
  assumes "hasGift neighbor hidden \<and> \<not> hasGift official hidden"
    "hasGift official evident"
  shows "\<exists> g. hasGift neighbor g \<and> \<not> hasGift official g \<and> (\<exists> h. hasGift official h)"
  by (rule recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself[where hasGift=hasGift and selfPerson=official and neighbor=neighbor and first=hidden and second=evident, OF assms])

lemma a_public_gesture_that_would_impair_the_good_of_others_does_not_make_every_inward_act_of_humility_harmful:
  fixes humble jeopardizesOffice :: "'a \<Rightarrow> bool"
    and inward outwardAct :: "'a"
  assumes "humble inward \<and> \<not> jeopardizesOffice inward"
    "humble outwardAct \<and> jeopardizesOffice outwardAct"
  shows "(\<exists> a. humble a \<and> jeopardizesOffice a) \<and> \<not> (\<forall> a. humble a \<longrightarrow> jeopardizesOffice a)"
  using assms by blast

definition has_illustrative_gift :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "has_illustrative_gift person gift \<longleftrightarrow> person = gift"
lemma mutual_esteem_in_philippians_is_consistent_when_the_ground_of_comparison_is_indexed_to_a_particular_good:
  "(\<forall>p q. p \<noteq> q \<longrightarrow> (\<exists>g. has_illustrative_gift q g \<and> \<not> has_illustrative_gift p g)) \<and>
   \<not> (\<exists>rank :: bool \<Rightarrow> nat. rank False < rank True \<and> rank True < rank False)"
  unfolding has_illustrative_gift_def by auto

lemma reverence_for_a_gift_in_a_neighbor_preserves_the_reservation_of_latria_to_god:
  fixes givenByGod :: "'g \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and honorGiftIn :: "'p \<Rightarrow> bool"
    and receivesLatria :: "'p \<Rightarrow> bool"
    and neighbor god :: "'p"
    and gift :: "'g"
  assumes "givenByGod gift"
    "possesses neighbor gift"
    "\<forall> p g. possesses p g \<longrightarrow> givenByGod g \<longrightarrow> honorGiftIn p"
    "\<forall> p. receivesLatria p \<longrightarrow> p = god"
    "neighbor \<noteq> god"
  shows "honorGiftIn neighbor \<and> \<not> receivesLatria neighbor"
  using assms by blast

lemma an_unseen_good_in_another_can_be_genuinely_possible_given_what_one_knows_without_asserting_that_it_is_present:
  fixes compatible hasHiddenGood :: "'w \<Rightarrow> bool"
    and first second :: "'w"
  assumes "compatible first \<and> hasHiddenGood first"
    "compatible second \<and> \<not> hasHiddenGood second"
  shows "(\<exists> w. compatible w \<and> hasHiddenGood w) \<and> \<not> (\<forall> w. compatible w \<longrightarrow> hasHiddenGood w) \<and> \<not> (\<forall> w. compatible w \<longrightarrow> \<not> hasHiddenGood w)"
  using assms by blast

lemma another_person_may_take_offense_at_an_appropriate_act_without_the_actor_giving_culpable_scandal:
  fixes upright occasionTaken givesCulpableOccasion :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "upright act"
    "occasionTaken act"
    "\<forall> a. upright a \<longrightarrow> \<not> givesCulpableOccasion a"
  shows "occasionTaken act \<and> \<not> givesCulpableOccasion act"
  by (rule a_person_can_take_offense_at_anothers_good_act[where upright=upright and occasionTaken=occasionTaken and givesCulpableOccasion=givesCulpableOccasion and act=act, OF assms])

lemma acting_for_the_sake_of_god_does_not_alone_specify_a_theological_virtues_immediate_object:
  fixes directedToGod hasGodForObject :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "directedToGod religion"
    "\<not> hasGodForObject religion"
  shows "\<not> (\<forall> v. directedToGod v \<longrightarrow> hasGodForObject v)"
  by (rule religion_provides_a_counterexample_to_identifying_every_divine_end_with_a_direct_divine_object[where reachesGodAsEnd=directedToGod and directlyHasGodAsObject=hasGodForObject and religion=religion, OF assms])

lemma a_difference_of_appetitive_powers_only_excludes_alliance_if_every_allied_virtue_must_share_the_same_power:
  fixes seat :: "'v \<Rightarrow> 'f"
    and allied :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and humility temperance :: "'v"
  assumes "seat humility \<noteq> seat temperance"
    "\<forall> v w. allied v w \<longrightarrow> seat v = seat w"
  shows "\<not> allied humility temperance"
  using assms by blast

lemma shared_matter_would_require_the_same_cardinal_alliance_only_if_matter_determined_the_alliance:
  fixes matter :: "'v \<Rightarrow> 'm"
    and familyOf :: "'v \<Rightarrow> 'c"
    and humility magnanimity :: "'v"
  assumes "matter humility = matter magnanimity"
    "familyOf humility \<noteq> familyOf magnanimity"
  shows "\<not> (\<forall> v w. matter v = matter w \<longrightarrow> familyOf v = familyOf w)"
  using assms by blast

lemma origens_measure_of_spirit_explains_humilitys_alliance_under_the_mode_of_temperance:
  fixes restrains sharesMode allied :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "restrains humility"
    "\<forall> v. restrains v \<longrightarrow> sharesMode v"
    "\<forall> v. sharesMode v \<longrightarrow> allied v"
  shows "allied humility"
  by (rule humility_can_be_allied_to_temperance_through_its_restraining_mode[where restrainsImmoderateHope=restrains and sharesTemperateMode=sharesMode and allied=allied and humility=humility, OF assms])

lemma a_theological_cause_of_a_moral_virtue_can_differ_from_that_virtues_immediate_field_of_action:
  fixes causedByReverence :: "'v \<Rightarrow> bool"
    and immediate :: "'v \<Rightarrow> 'o"
    and humility :: "'v"
    and ownAspiration god :: "'o"
  assumes "causedByReverence humility"
    "immediate humility = ownAspiration"
    "ownAspiration \<noteq> god"
  shows "\<exists> v. causedByReverence v \<and> immediate v \<noteq> god"
  using assms by metis

lemma the_earlier_classification_by_mode_includes_an_allied_virtue_without_the_principal_virtues_tactile_matter:
  fixes restrains tactile allied :: "'v \<Rightarrow> bool"
    and humility :: "'v"
  assumes "restrains humility"
    "\<not> tactile humility"
    "\<forall> v. restrains v \<longrightarrow> allied v"
  shows "\<exists> v. allied v \<and> \<not> tactile v"
  by (rule clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter[where restrainingMode=restrains and tactileMatter=tactile and allied=allied and clemency=humility, OF assms])

lemma fortitudes_firmness_and_temperances_restraint_distinguish_the_two_alliances_in_the_same_matter:
  fixes grouped :: "'v \<Rightarrow> 'c"
    and matter :: "'v \<Rightarrow> 'm"
    and humility magnanimity :: "'v"
    and temperance fortitude :: "'c"
  assumes "matter humility = matter magnanimity"
    "grouped humility = temperance"
    "grouped magnanimity = fortitude"
    "temperance \<noteq> fortitude"
  shows "matter humility = matter magnanimity \<and> humility \<noteq> magnanimity"
  using assms by metis

end
