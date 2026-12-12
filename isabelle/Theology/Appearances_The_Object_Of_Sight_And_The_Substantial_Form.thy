theory Appearances_The_Object_Of_Sight_And_The_Substantial_Form
  imports The_Beginnings_Of_Presence_And_The_Limits_Of_Annihilation
begin

lemma the_loss_of_the_prior_substance_excludes_the_later_accidents_if_the_dependency_is_unqualified:
  fixes after :: "'t"
    and originalSubstance accidents :: "'t \<Rightarrow> bool"
  assumes "\<not> originalSubstance after"
    "\<forall> t. accidents t \<longrightarrow> originalSubstance t"
  shows "\<not> accidents after"
  using assms by blast

lemma the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes:
  fixes stage :: "'t"
    and primarySupport secondaryPresent effect :: "'t \<Rightarrow> bool"
  assumes "primarySupport stage"
    "\<not> secondaryPresent stage"
    "\<forall> t. primarySupport t \<longrightarrow> effect t"
  shows "(effect stage \<and> \<not> secondaryPresent stage) \<and> \<not> (\<forall> t. effect t \<longrightarrow> secondaryPresent t)"
  using assms by blast

lemma ordinary_inference_from_appearances_would_be_deceptive_here_if_every_appearance_entitled_the_same_substance_judgment:
  fixes after :: "'t"
    and looksBread reallyBread correctlyInferred :: "'t \<Rightarrow> bool"
  assumes "looksBread after"
    "\<not> reallyBread after"
    "\<forall> t. correctlyInferred t \<longrightarrow> looksBread t \<longrightarrow> reallyBread t"
  shows "\<not> correctlyInferred after"
  using assms by blast

lemma veridical_sensation_of_the_accidents_and_a_different_faith_judgment_about_substance_can_both_be_true:
  fixes color presence :: "'c"
    and sensed affirmed trueOf :: "'c \<Rightarrow> bool"
  assumes "sensed color"
    "\<forall> c. sensed c \<longrightarrow> trueOf c"
    "affirmed presence"
    "\<forall> c. affirmed c \<longrightarrow> trueOf c"
    "\<not> sensed presence"
  shows "(trueOf color \<and> trueOf presence) \<and> color \<noteq> presence \<and> \<not> (\<forall> c. trueOf c \<longrightarrow> sensed c)"
  using assms by metis

lemma assuming_that_sense_decides_the_substance_would_put_the_faith_judgment_at_odds_with_that_assumption:
  fixes altar :: "'g"
    and sensoryBread substantialBread affirmedBody :: "'g \<Rightarrow> bool"
  assumes "sensoryBread altar"
    "\<forall> g. sensoryBread g \<longrightarrow> substantialBread g"
    "\<forall> g. affirmedBody g \<longrightarrow> \<not> substantialBread g"
  shows "\<not> affirmedBody altar"
  using assms by blast

lemma a_faith_claim_about_a_substance_beyond_sense_cannot_be_refuted_merely_by_the_unchanged_sensible_profile:
  fixes before after :: "'t"
    and sensibleProfile :: "'t \<Rightarrow> 's"
    and presence :: "'t \<Rightarrow> bool"
  assumes "sensibleProfile before = sensibleProfile after"
    "\<not> presence before"
    "presence after"
  shows "\<not> (\<forall> x y. sensibleProfile x = sensibleProfile y \<longrightarrow> (presence x \<longleftrightarrow> presence y))"
  by (rule identical_sensible_appearances_are_compatible_with_a_difference_in_what_faith_affirms[where before=before and after=after and sensibleProfile=sensibleProfile and realPresence=presence, OF assms(1-3)])

lemma making_every_persistent_feature_a_subject_of_change_would_force_the_accidents_to_be_such_a_subject:
  fixes accidents :: "'f"
    and persists isSubject :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. persists f \<longrightarrow> isSubject f"
    "\<not> isSubject accidents"
  shows "\<not> persists accidents"
  using assms by blast

lemma a_feature_can_resemble_a_persisting_subject_while_the_conversion_lacks_a_proper_common_subject:
  fixes accidents :: "'f"
    and persists resemblesSubject isSubject :: "'f \<Rightarrow> bool"
  assumes "persists accidents"
    "\<forall> f. persists f \<longrightarrow> resemblesSubject f"
    "\<not> isSubject accidents"
  shows "resemblesSubject accidents \<and> \<not> (\<forall> f. resemblesSubject f \<longrightarrow> isSubject f)"
  using assms by blast

lemma the_unseen_reality_honored_through_a_visible_sign_requires_the_particular_eucharistic_identification:
  fixes sign body other :: "'o"
    and visible invisible honored :: "'o \<Rightarrow> bool"
    and signifies :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "visible sign"
    "signifies sign body \<and> invisible body"
    "\<forall> x y. visible x \<longrightarrow> signifies x y \<longrightarrow> invisible y \<longrightarrow> honored y"
    "invisible other \<and> \<not> signifies sign other"
  shows "(honored body \<and> signifies sign body) \<and> \<not> (\<forall> y. invisible y \<longrightarrow> signifies sign y)"
  by (rule the_honoring_of_an_unseen_reality_under_a_visible_sign_requires_a_further_premise_to_identify_it_as_the_body[where sign=sign and body=body and other=other and visible=visible and invisible=invisible and honored=honored and pointsTo=signifies, OF assms(1-4)])

lemma the_same_sacramental_appearance_can_remove_two_visual_obstacles_while_leaving_an_object_for_faith:
  fixes rite :: "'m"
    and showsFlesh showsDrinking occasionsAversion occasionsRidicule receivedByFaith :: "'m \<Rightarrow> bool"
  assumes "\<not> showsFlesh rite"
    "\<not> showsDrinking rite"
    "\<forall> m. occasionsAversion m \<longrightarrow> showsFlesh m"
    "\<forall> m. occasionsRidicule m \<longrightarrow> showsDrinking m"
    "receivedByFaith rite"
  shows "(\<not> occasionsAversion rite \<and> \<not> occasionsRidicule rite) \<and> receivedByFaith rite"
proof
  show "\<not> occasionsAversion rite \<and> \<not> occasionsRidicule rite" by (rule one_mode_of_sacramental_presentation_can_avoid_both_the_sight_occasioning_revulsion_and_the_occasion_for_ridicule[where sacramental=rite and showsRawFlesh=showsFlesh and visiblyAppearsToDrinkBlood=showsDrinking and groundsRevulsion=occasionsAversion and groundsTaunt=occasionsRidicule, OF assms(1-4)])
  show "receivedByFaith rite" by (rule assms(5))
qed

lemma if_every_form_attained_by_art_were_an_accident_the_bread_form_would_survive_with_the_accidents:
  fixes breadForm :: "'f"
    and madeByArt accidental persists :: "'f \<Rightarrow> bool"
  assumes "madeByArt breadForm"
    "\<forall> f. madeByArt f \<longrightarrow> accidental f"
    "\<forall> f. accidental f \<longrightarrow> persists f"
  shows "persists breadForm"
  using assms by blast

lemma art_can_order_natural_causes_without_making_the_form_they_produce_merely_accidental:
  fixes breadForm :: "'f"
    and preparedByArt throughNature substantial accidental :: "'f \<Rightarrow> bool"
  assumes "preparedByArt breadForm"
    "throughNature breadForm"
    "\<forall> f. throughNature f \<longrightarrow> substantial f"
    "\<forall> f. substantial f \<longrightarrow> \<not> accidental f"
  shows "(preparedByArt breadForm \<and> substantial breadForm) \<and> \<not> (\<forall> f. preparedByArt f \<longrightarrow> accidental f)"
  using assms by blast

lemma the_argument_from_the_soul_requires_exhausting_the_ways_the_bread_form_could_cease:
  fixes persists becomesSoul :: "bool"
  assumes "persists \<or> becomesSoul"
    "\<not> becomesSoul"
  shows "persists"
  using assms by blast

lemma giving_bodily_being_and_giving_this_life_are_distinct_descriptions_even_where_one_soul_gives_both:
  fixes bodily living :: "'r"
    and givenBySoul reachedAsSuch :: "'r \<Rightarrow> bool"
  assumes "givenBySoul bodily \<and> givenBySoul living"
    "reachedAsSuch bodily"
    "\<not> reachedAsSuch living"
  shows "(givenBySoul bodily \<and> givenBySoul living) \<and> bodily \<noteq> living \<and> \<not> (\<forall> r. givenBySoul r \<longrightarrow> reachedAsSuch r)"
  using assms by metis

lemma continuing_nourishment_would_require_the_old_substantial_form_if_the_operation_had_no_other_possible_source:
  fixes after :: "'s"
    and nutritive hasBreadForm :: "'s \<Rightarrow> bool"
  assumes "nutritive after"
    "\<forall> s. nutritive s \<longrightarrow> hasBreadForm s"
  shows "hasBreadForm after"
  using assms by blast

lemma a_miraculously_conferred_operation_can_remain_after_its_ordinary_material_or_formal_principle_has_ceased:
  fixes species :: "'e"
    and conferred nourishes hasBreadForm :: "'e \<Rightarrow> bool"
  assumes "conferred species"
    "\<forall> e. conferred e \<longrightarrow> nourishes e"
    "\<not> hasBreadForm species"
  shows "nourishes species \<and> \<not> (\<forall> e. nourishes e \<longrightarrow> hasBreadForm e)"
  using assms by blast

lemma conversion_of_every_constituent_of_the_former_substance_excludes_the_persistence_of_its_substantial_form:
  fixes form :: "'f"
    and constituent persistsAsBefore :: "'f \<Rightarrow> bool"
  assumes "constituent form"
    "\<forall> f. constituent f \<longrightarrow> \<not> persistsAsBefore f"
  shows "\<not> persistsAsBefore form"
  using assms by blast

lemma a_remaining_bread_form_can_be_excluded_by_examining_its_own_matter_alien_matter_and_separate_existence:
  fixes persists inOwn inOther apart breadRemains intellectual :: "bool"
  assumes "persists \<longrightarrow> inOwn \<or> inOther \<or> apart"
    "inOwn \<longrightarrow> breadRemains"
    "\<not> breadRemains"
    "\<not> inOther"
    "apart \<longrightarrow> intellectual"
    "\<not> intellectual"
  shows "\<not> persists"
  using assms by blast

end
