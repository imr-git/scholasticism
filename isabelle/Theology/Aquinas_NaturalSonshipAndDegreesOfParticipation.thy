theory Aquinas_NaturalSonshipAndDegreesOfParticipation
  imports Aquinas_PaternityAndTheIndividualSubjectNamed
begin

lemma the_priority_of_a_common_concept_would_place_our_father_first_only_if_the_two_uses_stood_in_that_order:
  fixes essential personal :: "'kind"
    and common proper :: "'kind \<Rightarrow> bool"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "common essential \<and> proper personal"
    "\<forall> x y. common x \<longrightarrow> proper y \<longrightarrow> prior x y"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior essential personal \<and> \<not> prior personal essential"
  using assms by blast

lemma basilian_reception_would_make_two_sonships_univocal_only_if_receiving_fixed_the_whole_account:
  fixes son creature :: "'kind"
    and receives :: "'kind \<Rightarrow> bool"
    and mode :: "'kind \<Rightarrow> 'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives son \<and> receives creature"
    "\<forall> p q. receives p \<longrightarrow> receives q \<longrightarrow> mode p = mode q"
    "\<forall> p q. mode p = mode q \<longrightarrow> \<not> prior p q"
  shows "mode son = mode creature \<and> \<not> prior son creature"
  using assms by blast

lemma the_title_firstborn_would_prove_one_univocal_account_only_if_every_comparison_required_it:
  fixes son creature :: "'kind"
    and compared sharedDefinition prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "compared son creature"
    "\<forall> p q. compared p q \<longrightarrow> sharedDefinition p q"
    "\<forall> p q. sharedDefinition p q \<longrightarrow> \<not> prior p q"
  shows "sharedDefinition son creature \<and> \<not> prior son creature"
  using assms by blast

lemma eternal_fatherhood_of_the_son_and_the_temporal_beginning_of_created_fatherhood_are_asymmetric:
  fixes beforeCreature :: "'kind"
    and ofSon ofCreature creatureExists :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. ofSon t"
    "\<forall> t. ofCreature t \<longrightarrow> creatureExists t"
    "\<not> creatureExists beforeCreature"
  shows "(\<exists> t. ofSon t \<and> \<not> ofCreature t) \<and> \<not> (\<forall> t. ofSon t \<longrightarrow> ofCreature t)"
  using assms by blast

lemma a_lion_and_a_brave_person_explain_the_priority_of_a_complete_account_over_a_limited_likeness:
  fixes lion braveHuman :: "'kind"
    and leonine courage :: "'kind \<Rightarrow> bool"
    and calledLion :: "'kind \<Rightarrow> bool"
  assumes "leonine lion \<and> courage lion \<and> calledLion lion"
    "\<not> leonine braveHuman \<and> courage braveHuman \<and> calledLion braveHuman"
  shows "(\<exists> p. calledLion p \<and> leonine p) \<and> (\<exists> p. calledLion p \<and> courage p \<and> \<not> leonine p) \<and> \<not> (\<forall> p. calledLion p \<longrightarrow> leonine p)"
  using assms by blast

lemma full_natural_likeness_places_the_son_first_while_the_creature_receives_a_derived_likeness:
  fixes father son creature :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and full participated :: "'person \<Rightarrow> bool"
    and primary :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature son = nature father"
    "nature creature \<noteq> nature father"
    "\<forall> p. nature p = nature father \<longrightarrow> full p"
    "participated creature"
    "\<forall> p q. full p \<longrightarrow> participated q \<longrightarrow> primary p q"
  shows "(full son \<and> primary son creature) \<and> son \<noteq> creature"
  using priority_of_the_personal_sense_of_fatherhood[where son=son and creature=creature and fullLikeness=full and participated=participated and primaryTo=primary, OF assms(3)[rule_format, OF assms(1)] assms(4,5)] assms(1-3) by metis

lemma vestige_image_adoption_and_glory_mark_distinguishable_degrees_of_created_likeness:
  fixes rain rational adopted blessed :: "'kind"
    and likeness :: "'kind \<Rightarrow> nat"
    and heir possesses :: "'kind \<Rightarrow> bool"
  assumes "likeness rain < likeness rational \<and> likeness rational < likeness adopted \<and> likeness adopted < likeness blessed"
    "heir adopted \<and> \<not> possesses adopted"
    "heir blessed \<and> possesses blessed"
  shows "likeness rain < likeness blessed \<and> (\<exists> p. heir p \<and> possesses p) \<and> \<not> (\<forall> p. heir p \<longrightarrow> possesses p)"
  using assms by (meson less_trans)

lemma the_artisans_prior_conception_can_explain_the_artifact_without_making_the_common_essential_predicate_prior_in_every_case:
  fixes commonAbsolute personalOrigin creatureRelation :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prior commonAbsolute personalOrigin"
    "prior personalOrigin creatureRelation"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "(prior commonAbsolute personalOrigin \<and> prior personalOrigin creatureRelation) \<and> \<not> prior creatureRelation personalOrigin"
  using assms by blast

lemma basil_distinguishes_reception_common_to_creatures_from_having_by_nature_what_is_received:
  fixes son creature :: "'kind"
    and receives byNature :: "'kind \<Rightarrow> bool"
  assumes "receives son \<and> receives creature"
    "byNature son \<and> (\<forall> p. byNature p \<longrightarrow> p = son)"
    "creature \<noteq> son"
  shows "(receives creature \<and> \<not> byNature creature) \<and> (\<forall> p q. byNature p \<longrightarrow> byNature q \<longrightarrow> p = q) \<and> \<not> (\<forall> p. receives p \<longrightarrow> byNature p)"
  using assms by metis

end
