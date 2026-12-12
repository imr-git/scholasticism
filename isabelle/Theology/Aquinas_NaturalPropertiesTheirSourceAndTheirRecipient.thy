theory Aquinas_NaturalPropertiesTheirSourceAndTheirRecipient
  imports Aquinas_TheSubjectThatSensesAndTheObjectThatItApprehends
begin

lemma a_rule_limiting_each_simple_source_to_one_effect_would_preclude_the_diverse_powers_of_the_soul:
  fixes soul :: "'person"
    and sight hearing :: "'kind"
    and simple :: "'person \<Rightarrow> bool"
    and originates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "simple soul"
    "sight \<noteq> hearing"
    "\<forall> s p q. simple s \<longrightarrow> originates s p \<longrightarrow> originates s q \<longrightarrow> p = q"
  shows "\<not> (originates soul sight \<and> originates soul hearing) \<and> \<not> (\<forall> p. originates soul p)"
  using assms by blast

lemma excluding_all_four_causes_would_exclude_derivation_of_a_power_from_the_essence:
  fixes soul :: "'person"
    and faculty :: "'kind"
    and source material formal active final :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x f. source x f \<longrightarrow> material x f \<or> formal x f \<or> active x f \<or> final x f"
    "\<not> material soul faculty \<and> \<not> formal soul faculty \<and> \<not> active soul faculty \<and> \<not> final soul faculty"
  shows "\<not> source soul faculty"
  using assms by blast

lemma the_exclusion_of_self_motion_reaches_the_production_of_powers_only_if_every_such_origin_is_a_change_of_the_soul:
  fixes soul :: "'person"
    and power :: "'kind"
    and changes :: "'person \<Rightarrow> bool"
    and results :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> changes soul"
    "\<forall> p s. results p s \<longrightarrow> changes s"
  shows "\<not> results power soul \<and> \<not> (\<forall> p. results p soul)"
  using assms by blast

lemma a_natural_property_has_a_source_named_by_its_account_given_the_causal_rule_for_proper_accidents:
  fixes soul :: "'person"
    and faculty :: "'kind"
    and proper names causes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "proper faculty soul"
    "\<forall> f s. proper f s \<longrightarrow> names f s"
    "\<forall> f s. proper f s \<longrightarrow> names f s \<longrightarrow> causes f s"
  shows "names faculty soul \<and> causes faculty soul"
  using assms by blast

lemma a_substantial_form_actualizes_a_recipient_without_prior_actual_being_whereas_a_quality_requires_an_already_actual_subject:
  fixes matter :: "'kind"
    and hot quantified accidental actual awaitsFirst :: "'kind \<Rightarrow> bool"
  assumes "awaitsFirst matter"
    "\<forall> x. hot x \<or> quantified x \<longrightarrow> accidental x"
    "\<forall> x. accidental x \<longrightarrow> actual x"
    "\<forall> x. awaitsFirst x \<longrightarrow> \<not> actual x"
  shows "(\<not> accidental matter \<and> \<not> (hot matter \<or> quantified matter)) \<and> \<not> (\<exists> x. awaitsFirst x \<and> accidental x)"
  proof -
  note h = a_subject_cannot_already_be_hot_or_quantified_at_a_stage_that_still_awaits_its_first_substantial_actuality[where matter=matter and hot=hot and quantified=quantified and accidental=accidental and actual=actual and awaitsFirst=awaitsFirst, OF assms]
  show ?thesis using h assms by blast
qed

lemma one_subject_can_receive_a_proper_quality_and_a_foreign_quality_without_producing_the_foreign_one:
  fixes recipient external :: "'person"
    and proper foreign :: "'kind"
    and receives produces :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receives recipient proper \<and> produces recipient proper"
    "receives recipient foreign \<and> produces external foreign \<and> \<not> produces recipient foreign"
  shows "(receives recipient proper \<and> receives recipient foreign \<and> proper \<noteq> foreign) \<and> recipient \<noteq> external \<and> \<not> (\<forall> s q. receives s q \<longrightarrow> produces s q)"
  using assms by metis

lemma both_classes_of_power_originate_in_the_soul_even_when_the_living_composite_is_their_subject:
  fixes soul composite :: "'person"
    and sight :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and rooted :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and actualThrough :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. bearer p = soul \<or> bearer p = composite"
    "actualThrough soul soul"
    "actualThrough composite soul"
    "\<forall> p x. actualThrough (bearer p) x \<longrightarrow> rooted p x"
    "bearer sight = composite"
    "composite \<noteq> soul"
  shows "(\<forall> p. rooted p soul) \<and> (rooted sight soul \<and> bearer sight \<noteq> soul) \<and> \<not> (\<forall> p. rooted p soul \<longrightarrow> bearer p = soul)"
  proof -
  note h = the_essence_of_the_soul_is_the_root_of_both_kinds_of_power[where soul=soul and bodySoul=composite and bearer=bearer and rootedIn=rooted and actualThrough=actualThrough, OF assms(1-4)]
  show ?thesis using h assms by metis
qed

lemma a_difference_of_recipients_or_an_order_of_outputs_can_individuate_effects_of_one_source:
  fixes soul :: "'person"
    and first second :: "'kind"
    and originates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and organ :: "'kind \<Rightarrow> 'person"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "originates soul first \<and> originates soul second"
    "organ first \<noteq> organ second \<or> rank first < rank second"
  shows "(originates soul first \<and> originates soul second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. originates soul x \<longrightarrow> originates soul y \<longrightarrow> x = y)"
  using assms by (metis less_irrefl)

lemma the_soul_can_be_an_active_and_final_principle_of_every_power_but_a_receiving_subject_of_only_some:
  fixes intellect sight :: "'kind"
    and active final receptive :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. active p \<and> final p"
    "receptive intellect"
    "\<not> receptive sight"
  shows "(active sight \<and> final sight \<and> \<not> receptive sight) \<and> intellect \<noteq> sight \<and> \<not> (\<forall> p. active p \<longrightarrow> receptive p)"
  using assms by metis

lemma a_natural_consequence_can_be_simultaneous_with_its_source_without_requiring_a_transition_in_its_subject:
  fixes light color :: "'kind"
    and onset :: "'kind \<Rightarrow> nat"
    and derives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and changes :: "'kind \<Rightarrow> bool"
  assumes "derives color light"
    "onset color = onset light"
    "\<not> changes light"
  shows "(derives color light \<and> \<not> onset light < onset color) \<and> \<not> (\<forall> p s. derives p s \<longrightarrow> changes s)"
  using assms by (metis less_irrefl)

end
