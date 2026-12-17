theory The_Object_Received_And_The_Profession_Made
  imports The_Sign_Alone_And_Union_By_Faith_Or_Vision
begin

lemma the_exclusion_of_a_person_without_formed_faith_from_eating_follows_only_in_the_sense_that_eating_requires_such_faith:
  fixes sinner :: "'p"
    and formed believesIn eats :: "'p \<Rightarrow> bool"
  assumes "\<not> formed sinner"
    "\<forall> p. believesIn p \<longrightarrow> formed p"
    "\<forall> p. eats p \<longrightarrow> believesIn p"
  shows "\<not> eats sinner"
  using assms by blast

lemma augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception:
  fixes person :: "'p"
    and outward spiritual formed :: "'p \<Rightarrow> bool"
  assumes "outward person"
    "\<not> formed person"
    "\<forall> p. spiritual p \<longrightarrow> formed p"
  shows "(outward person \<and> \<not> spiritual person) \<and> \<not> (\<forall> p. outward p \<longrightarrow> spiritual p)"
  using assms by blast

lemma extending_the_exclusion_from_lack_of_faith_to_lack_of_charity_requires_identifying_having_the_signified_disposition_as_a_condition_of_outward_eating:
  fixes sinner :: "'p"
    and faith charity eligible :: "'p \<Rightarrow> bool"
  assumes "\<not> charity sinner"
    "\<forall> p. eligible p \<longrightarrow> faith p"
    "(\<forall> p. eligible p \<longrightarrow> faith p) \<longrightarrow> (\<forall> p. eligible p \<longrightarrow> charity p)"
  shows "\<not> eligible sinner"
  using assms by blast

lemma receiving_what_is_truly_under_the_species_and_using_it_intentionally_as_a_sacrament_are_distinct_predicates:
  fixes unaware intending :: "'p"
    and takes intends usesAsRite :: "'p \<Rightarrow> bool"
  assumes "takes unaware \<and> takes intending"
    "\<not> intends unaware \<and> intends intending"
    "\<forall> p. usesAsRite p \<longleftrightarrow> takes p \<and> intends p"
  shows "(takes unaware \<and> \<not> usesAsRite unaware) \<and> usesAsRite intending \<and> \<not> (\<forall> p. takes p \<longrightarrow> usesAsRite p)"
  using assms by blast

lemma the_comparison_with_an_irrational_animal_requires_the_ability_to_receive_to_be_ordered_by_moral_acceptability:
  fixes animal sinner :: "'p"
    and below :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and canReceive :: "'p \<Rightarrow> bool"
  assumes "below sinner animal"
    "\<not> canReceive animal"
    "\<forall> x y. below x y \<longrightarrow> canReceive x \<longrightarrow> canReceive y"
  shows "\<not> canReceive sinner"
  using assms by blast

lemma an_unintending_contact_can_coexist_with_the_continuing_presence_without_adding_a_third_intentional_mode_of_eating:
  fixes unwitting :: "'p"
    and takes present intends properUse :: "'p \<Rightarrow> bool"
  assumes "takes unwitting"
    "present unwitting"
    "\<not> intends unwitting"
    "\<forall> p. properUse p \<longrightarrow> intends p"
  shows "(takes unwitting \<and> present unwitting \<and> \<not> properUse unwitting) \<and> \<not> (\<forall> p. takes p \<longrightarrow> properUse p)"
  using assms by blast

lemma pauls_warning_of_judgment_and_augustines_altar_example_exhibit_a_recipient_affected_adversely_after_receiving:
  fixes person :: "'p"
    and receives judged just :: "'p \<Rightarrow> bool"
  assumes "receives person"
    "judged person"
    "\<forall> p. judged p \<longrightarrow> \<not> just p"
  shows "\<exists> p. receives p \<and> \<not> just p"
  using assms by blast

lemma the_sinners_first_contact_cannot_end_the_presence_under_the_same_threshold_that_later_digestion_can_cross:
  fixes contact digestion :: "'c"
    and changes preserves remains :: "'c \<Rightarrow> bool"
  assumes "changes contact \<and> changes digestion"
    "preserves contact \<and> \<not> preserves digestion"
    "\<forall> c. remains c \<longleftrightarrow> preserves c"
  shows "(remains contact \<and> \<not> remains digestion) \<and> \<not> (\<forall> c. changes c \<longrightarrow> \<not> remains c)"
  by (rule slight_and_kind_destroying_changes_yield_different_verdicts_under_the_prior_substances_counterfactual_threshold[where slight=contact and destructive=digestion and altered=changes and wouldPreserveBread=preserves and presenceRemains=remains, OF assms(1-3)])

lemma the_gospel_examples_of_healing_by_touch_transfer_to_the_rite_only_if_the_two_contacts_have_the_same_normative_scope:
  fixes touch communion :: "'a"
    and permitted :: "'a \<Rightarrow> bool"
    and sameDignity :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "permitted touch"
    "sameDignity touch communion"
    "\<forall> a b. sameDignity a b \<longrightarrow> permitted a \<longrightarrow> permitted b"
  shows "permitted communion"
  using assms by blast

lemma a_touch_in_the_gospel_and_a_rite_professing_union_can_have_different_conditions_for_truthful_use:
  fixes touch communion :: "'a"
    and christ :: "'o"
    and objectOf :: "'a \<Rightarrow> 'o"
    and professes :: "'a \<Rightarrow> bool"
  assumes "objectOf touch = christ \<and> \<not> professes touch"
    "objectOf communion = christ \<and> professes communion"
  shows "objectOf touch = objectOf communion \<and> \<not> (\<forall> a b. objectOf a = objectOf b \<longrightarrow> professes a \<longrightarrow> professes b)"
  using assms by metis

lemma the_medicine_analogy_proves_eligibility_for_every_medicine_only_if_all_remedies_apply_to_every_state_of_infirmity:
  fixes person :: "'p"
    and meal :: "'r"
    and sick :: "'p \<Rightarrow> bool"
    and remedy :: "'r \<Rightarrow> bool"
    and fitted :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sick person"
    "remedy meal"
    "\<forall> r p. remedy r \<longrightarrow> sick p \<longrightarrow> fitted r p"
  shows "fitted meal person"
  using assms by blast

lemma the_order_of_cleansing_and_strengthening_allows_two_remedies_to_have_different_recipient_conditions:
  fixes person :: "'p"
    and penance meal :: "'r"
    and ready fitted :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "ready penance person \<and> \<not> ready meal person"
    "\<forall> r p. fitted r p \<longleftrightarrow> ready r p"
  shows "(fitted penance person \<and> \<not> fitted meal person) \<and> \<not> (\<forall> r s p. fitted r p \<longrightarrow> fitted s p)"
  using assms by blast

lemma treating_the_sacrament_as_a_great_good_that_cannot_be_abused_in_any_sense_would_exclude_sin_in_its_use:
  fixes meal :: "'g"
    and great abused sinInUse :: "'g \<Rightarrow> bool"
  assumes "great meal"
    "\<forall> g. great g \<longrightarrow> \<not> abused g"
    "\<forall> g. sinInUse g \<longrightarrow> abused g"
  shows "\<not> sinInUse meal"
  using assms by blast

lemma something_incapable_of_being_the_principle_of_a_bad_act_can_still_be_the_object_of_a_bad_act:
  fixes virtue :: "'g"
    and pride :: "'a"
    and objectOf principleOf :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and wrong :: "'a \<Rightarrow> bool"
  assumes "objectOf virtue pride \<and> wrong pride"
    "\<forall> a. wrong a \<longrightarrow> \<not> principleOf virtue a"
  shows "(objectOf virtue pride \<and> \<not> principleOf virtue pride) \<and> \<not> (\<forall> g a. objectOf g a \<longrightarrow> principleOf g a)"
  using assms by blast

lemma public_permission_to_look_would_authorize_receiving_only_if_the_relevant_conditions_were_shared_by_all_sensory_contacts:
  fixes observer :: "'p"
    and mayLook mayEat :: "'p \<Rightarrow> bool"
  assumes "mayLook observer"
    "\<forall> p. mayLook p \<longrightarrow> mayEat p"
  shows "mayEat observer"
  using assms by blast

lemma the_discipline_for_looking_at_the_sign_can_admit_a_baptized_person_who_lacks_the_condition_set_for_receiving:
  fixes person :: "'p"
    and baptized joined mayLook mayEat :: "'p \<Rightarrow> bool"
  assumes "baptized person \<and> \<not> joined person"
    "\<forall> p. baptized p \<longrightarrow> mayLook p"
    "\<forall> p. mayEat p \<longrightarrow> joined p"
  shows "(mayLook person \<and> \<not> mayEat person) \<and> \<not> (\<forall> p. mayLook p \<longrightarrow> mayEat p)"
  using assms by blast

lemma the_possibility_of_an_unrecognized_fault_challenges_a_requirement_of_absolute_self_certainty_before_any_reception:
  fixes person :: "'p"
    and noKnownFault certain mayReceive :: "'p \<Rightarrow> bool"
  assumes "noKnownFault person"
    "\<not> certain person"
    "\<forall> p. mayReceive p \<longrightarrow> certain p"
  shows "noKnownFault person \<and> \<not> mayReceive person"
  using assms by blast

lemma the_same_absence_of_consciousness_can_occur_in_a_negligent_recipient_and_in_one_who_has_examined_and_amended:
  fixes negligent penitent :: "'p"
    and unaware neglect sorrow amendment culpable :: "'p \<Rightarrow> bool"
  assumes "unaware negligent \<and> unaware penitent"
    "neglect negligent"
    "\<forall> p. neglect p \<longrightarrow> culpable p"
    "sorrow penitent \<and> amendment penitent"
    "\<forall> p. sorrow p \<longrightarrow> amendment p \<longrightarrow> \<not> culpable p"
  shows "(unaware negligent \<and> culpable negligent) \<and> (unaware penitent \<and> \<not> culpable penitent) \<and> \<not> (\<forall> p. unaware p \<longrightarrow> culpable p)"
  using assms by blast

lemma the_pauline_warning_applies_to_a_recipient_in_grave_fault_given_the_glosss_specification_of_unworthiness:
  fixes person :: "'p"
    and eats inCrime unworthy judged :: "'p \<Rightarrow> bool"
  assumes "eats person"
    "inCrime person"
    "\<forall> p. inCrime p \<longrightarrow> unworthy p"
    "\<forall> p. eats p \<longrightarrow> unworthy p \<longrightarrow> judged p"
  shows "judged person"
  using assms by blast

lemma absence_of_formed_faith_frustrates_the_profession_of_membership_expressed_by_the_act_of_reception:
  fixes person :: "'p"
    and eats professes joined formed inGraveFault :: "'p \<Rightarrow> bool"
  assumes "eats person"
    "\<forall> p. eats p \<longrightarrow> professes p"
    "inGraveFault person"
    "\<forall> p. inGraveFault p \<longrightarrow> \<not> formed p"
    "\<forall> p. joined p \<longrightarrow> formed p"
  shows "\<exists> p. professes p \<and> \<not> joined p"
proof -
  have missing: "\<not> joined person" using assms(3-5) by blast
  show ?thesis by (rule a_profession_of_union_and_the_absence_of_union_make_a_sacramental_sign_false_in_its_use[where recipient=person and receives=eats and professesUnion=professes and hasUnion=joined, OF assms(1,2) missing])
qed

end
