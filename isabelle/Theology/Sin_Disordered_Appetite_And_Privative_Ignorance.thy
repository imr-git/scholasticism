theory Sin_Disordered_Appetite_And_Privative_Ignorance
  imports Lombard_Ancestral_Disorder_Arguments Passions_In_Christ
begin

lemma the_psalms_first_person_confession_implies_personal_guilt_if_the_one_uttering_it_is_always_the_bearer_of_the_fault:
  fixes christ :: "'p"
    and utters bearsFault :: "'p \<Rightarrow> bool"
  assumes "utters christ"
    "\<forall> p. utters p \<longrightarrow> bearsFault p"
  shows "bearsFault christ"
  using assms by blast

lemma the_head_may_utter_the_members_words_of_fault_without_himself_being_the_person_who_committed_it:
  fixes head member :: "'p"
    and speaksFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and bearsFault uttersConfession :: "'p \<Rightarrow> bool"
  assumes "speaksFor head member"
    "bearsFault member"
    "\<forall> p q. speaksFor p q \<longrightarrow> bearsFault q \<longrightarrow> uttersConfession p"
    "\<not> bearsFault head"
  shows "(uttersConfession head \<and> bearsFault member) \<and> \<not> (\<forall> p. uttersConfession p \<longrightarrow> bearsFault p)"
  using assms by blast

lemma the_unqualified_original_presence_in_adam_read_into_romans_would_extend_inherited_fault_to_christ:
  fixes christ :: "'p"
    and descended originallyInAdam inherited :: "'p \<Rightarrow> bool"
  assumes "descended christ"
    "\<forall> p. descended p \<longrightarrow> originallyInAdam p"
    "\<forall> p. originallyInAdam p \<longrightarrow> inherited p"
  shows "inherited christ"
  using assms by blast

lemma material_descent_from_adam_remains_when_the_seminal_mode_required_for_inheritance_is_absent:
  fixes christ :: "'p"
    and material seminal inherited fromVirgin :: "'p \<Rightarrow> bool"
  assumes "fromVirgin christ"
    "\<forall> p. fromVirgin p \<longrightarrow> material p"
    "\<not> seminal christ"
    "\<forall> p. inherited p \<longrightarrow> seminal p"
  shows "material christ \<and> \<not> inherited christ \<and> \<not> (\<forall> p. material p \<longrightarrow> inherited p)"
proof -
  have f: "material christ" using assms(1,2) by blast
  have h: "\<not> inherited christ \<and> \<not> (\<forall>p. material p \<longrightarrow> inherited p)"
    by (rule christs_descent_defeats_an_unqualified_inference_from_adamic_flesh_to_inherited_fault[where christ=christ and adamic=material and disorderedMode=seminal and inherited=inherited, OF f assms(3,4)])
  from f h show ?thesis by blast
qed

lemma the_inference_from_succor_to_personal_sin_needs_a_rule_that_the_helper_has_undergone_the_sufferers_very_fault:
  fixes fault :: "'a"
    and need givesAid undergone :: "'a \<Rightarrow> bool"
  assumes "need fault"
    "\<forall> a. need a \<longrightarrow> givesAid a"
    "\<forall> a. givesAid a \<longrightarrow> undergone a"
  shows "undergone fault"
  using assms by blast

lemma being_made_sin_in_second_corinthians_implies_personal_guilt_only_if_sin_denotes_a_fault_of_the_victim:
  fixes christ :: "'p"
    and calledSin madeSo personallyGuilty :: "'p \<Rightarrow> bool"
  assumes "calledSin christ"
    "\<forall> p. calledSin p \<longrightarrow> madeSo p"
    "\<forall> p. madeSo p \<longrightarrow> personallyGuilty p"
  shows "personallyGuilty christ"
  using assms by blast

lemma the_sacrificial_reading_of_sin_in_hosea_and_paul_does_not_ascribe_the_offense_to_the_victim:
  fixes christ :: "'p"
    and victim namedSin guilty :: "'p \<Rightarrow> bool"
  assumes "victim christ"
    "\<forall> p. victim p \<longrightarrow> namedSin p"
    "\<not> guilty christ"
  shows "(namedSin christ \<and> \<not> guilty christ) \<and> \<not> (\<forall> p. namedSin p \<longrightarrow> guilty p)"
  using assms by blast

lemma the_requirement_of_an_example_for_penitents_implies_personal_sin_if_modeling_penance_requires_ones_own_offense:
  fixes christ :: "'p"
    and exemplarOfPenance guilty :: "'p \<Rightarrow> bool"
    and needExample :: "bool"
  assumes "needExample"
    "needExample \<longrightarrow> exemplarOfPenance christ"
    "\<forall> p. exemplarOfPenance p \<longrightarrow> guilty p"
  shows "guilty christ"
  using assms by blast

lemma voluntary_bearing_of_penalty_for_others_exemplifies_the_praiseworthy_element_in_penance:
  fixes christ :: "'p"
    and suffersForOthers acceptsPenalty exemplifies guilty :: "'p \<Rightarrow> bool"
  assumes "suffersForOthers christ"
    "\<forall> p. suffersForOthers p \<longrightarrow> acceptsPenalty p"
    "\<forall> p. acceptsPenalty p \<longrightarrow> exemplifies p"
    "\<not> guilty christ"
  shows "(exemplifies christ \<and> \<not> guilty christ) \<and> \<not> (\<forall> p. exemplifies p \<longrightarrow> guilty p)"
  using assms by blast

lemma the_challenge_in_john_excludes_a_fault_on_the_reading_that_any_fault_could_be_truly_brought_home:
  fixes actual convictable :: "'f \<Rightarrow> bool"
  assumes "\<not> (\<exists> f. convictable f)"
    "\<forall> f. actual f \<longrightarrow> convictable f"
  shows "\<not> (\<exists> f. actual f)"
  using assms by blast

lemma bodily_passibility_and_disordered_appetite_follow_together_only_if_the_first_always_implies_loss_of_original_justice:
  fixes passible lostJustice rebellious :: "bool"
  assumes "passible"
    "passible \<longrightarrow> lostJustice"
    "lostJustice \<longrightarrow> rebellious"
  shows "rebellious"
  using assms by blast

lemma natural_obedience_of_sensitive_appetite_to_reason_differs_from_the_bodys_exposure_to_suffering:
  fixes appetite bodilyProcess :: "'m"
    and subjectToReason obeys passible :: "'m \<Rightarrow> bool"
  assumes "subjectToReason appetite"
    "\<forall> m. subjectToReason m \<longrightarrow> obeys m"
    "passible bodilyProcess \<and> \<not> subjectToReason bodilyProcess"
  shows "(obeys appetite \<and> passible bodilyProcess) \<and> appetite \<noteq> bodilyProcess"
  using assms by blast

lemma the_flesh_desiring_what_it_finds_pleasant_entails_the_fomes_only_if_every_such_desire_is_disordered:
  fixes hunger :: "'m"
    and natural pleasantDesire fomes :: "'m \<Rightarrow> bool"
  assumes "natural hunger"
    "\<forall> m. natural m \<longrightarrow> pleasantDesire m"
    "\<forall> m. pleasantDesire m \<longrightarrow> fomes m"
  shows "fomes hunger"
  using assms by blast

lemma the_victors_crown_entails_internal_rebellion_only_if_every_victory_is_over_ones_own_disordered_appetite:
  fixes christ :: "'p"
    and crowned victorious internalFomes :: "'p \<Rightarrow> bool"
  assumes "crowned christ"
    "\<forall> p. crowned p \<longrightarrow> victorious p"
    "\<forall> p. victorious p \<longrightarrow> internalFomes p"
  shows "internalFomes christ"
  using assms by blast

lemma victory_over_an_external_adversary_can_coexist_with_the_spirits_complete_government_of_sensitive_appetite:
  fixes christ :: "'p"
    and ordered internallyResists externalVictory crowned :: "'p \<Rightarrow> bool"
  assumes "ordered christ"
    "\<forall> p. ordered p \<longrightarrow> \<not> internallyResists p"
    "externalVictory christ"
    "\<forall> p. externalVictory p \<longrightarrow> crowned p"
  shows "(crowned christ \<and> \<not> internallyResists christ) \<and> \<not> (\<forall> p. crowned p \<longrightarrow> internallyResists p)"
  using assms by blast

lemma matthews_attribution_of_the_birth_to_the_spirit_reaches_the_fomes_through_a_premise_about_disordered_inclination:
  fixes christ :: "'p"
    and conceivedOfSpirit disordered hasFomes :: "'p \<Rightarrow> bool"
  assumes "conceivedOfSpirit christ"
    "\<forall> p. conceivedOfSpirit p \<longrightarrow> \<not> disordered p"
    "\<forall> p. hasFomes p \<longrightarrow> disordered p"
  shows "\<not> hasFomes christ"
  using assms by blast

lemma assuming_a_nature_lacking_natural_foreknowledge_yields_actual_ignorance_only_if_no_other_principle_supplies_it:
  fixes christ :: "'p"
    and human lacksNaturally ignorant :: "'p \<Rightarrow> bool"
  assumes "human christ"
    "\<forall> p. human p \<longrightarrow> lacksNaturally p"
    "\<forall> p. lacksNaturally p \<longrightarrow> ignorant p"
  shows "ignorant christ"
  using assms by blast

lemma knowledge_from_personal_union_can_exceed_the_information_available_from_human_nature_as_such:
  fixes future :: "'o"
    and naturallyKnown revealed known :: "'o \<Rightarrow> bool"
  assumes "\<not> naturallyKnown future"
    "revealed future"
    "\<forall> x. revealed x \<longrightarrow> known x"
  shows "(known future \<and> \<not> naturallyKnown future) \<and> \<not> (\<forall> x. \<not> naturallyKnown x \<longrightarrow> \<not> known x)"
  using assms by blast

lemma pauls_claim_that_christ_knew_no_sin_implies_a_cognitive_deficiency_if_knowledge_by_experience_exhausts_knowledge_of_it:
  fixes fault :: "'o"
    and experienced known :: "'o \<Rightarrow> bool"
  assumes "\<not> experienced fault"
    "\<forall> x. known x \<longrightarrow> experienced x"
  shows "\<not> known fault"
  using assms by blast

lemma isaiahs_temporal_clause_yields_ignorance_only_if_it_places_a_time_of_personal_human_existence_before_knowledge:
  fixes human knowsParents :: "'t \<Rightarrow> bool"
    and beforeNaming :: "'t \<Rightarrow> bool"
  assumes "\<exists> t. human t \<and> beforeNaming t"
    "\<forall> t. beforeNaming t \<longrightarrow> \<not> knowsParents t"
  shows "\<exists> t. human t \<and> \<not> knowsParents t"
  using assms by blast

lemma the_magi_can_arrive_before_the_child_utters_the_names_without_deciding_when_he_knows_them:
  fixes visit :: "'t"
    and knows uttersNames receivesGifts :: "'t \<Rightarrow> bool"
  assumes "receivesGifts visit"
    "\<not> uttersNames visit"
    "knows visit"
  shows "(receivesGifts visit \<and> knows visit \<and> \<not> uttersNames visit) \<and> \<not> (\<forall> t. knows t \<longrightarrow> uttersNames t)"
  using assms by blast

lemma illuminating_those_in_darkness_requires_the_illuminator_to_possess_the_light_he_gives:
  fixes supplies known ignorant :: "'o \<Rightarrow> bool"
  assumes "\<forall> x. supplies x"
    "\<forall> x. supplies x \<longrightarrow> known x"
    "\<forall> x. ignorant x \<longrightarrow> \<not> known x"
  shows "\<forall> x. \<not> ignorant x"
  using assms by blast

end
