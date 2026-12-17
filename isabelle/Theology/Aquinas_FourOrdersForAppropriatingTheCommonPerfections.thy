theory Aquinas_FourOrdersForAppropriatingTheCommonPerfections
  imports Aquinas_ManifestingPersonalOriginsByCommonAttributes
begin

lemma aquinas_uses_augustines_eternity_clause_while_retaining_hilarys_image_and_gift_clauses:
  fixes hilary augustine lombard aquinas :: "'person"
    and infinity eternity :: "'kind"
    and first second third :: "'person \<Rightarrow> 'kind"
  assumes "first hilary = infinity"
    "first augustine = eternity"
    "first lombard = first augustine"
    "infinity \<noteq> eternity"
    "second hilary = second augustine \<and> second augustine = second lombard"
    "third hilary = third augustine \<and> third augustine = third lombard"
    "first aquinas = first lombard \<and> second aquinas = second lombard \<and> third aquinas = third lombard"
  shows "first aquinas = eternity \<and> first aquinas \<noteq> first hilary \<and> second aquinas = second hilary \<and> third aquinas = third hilary"
  using hilarys_baptismal_triad_and_augustines_citation_agree_in_the_last_two_assignments_while_the_first_words_differ[where hilary=hilary and augustine=augustine and lombard=lombard and infinity=infinity and eternity=eternity and first=first and second=second and third=third, OF assms(1-6)] assms(7) by metis

lemma classifying_duration_form_and_use_under_being_and_operation_excludes_the_triad_only_on_an_inheritance_rule:
  fixes eternity beauty use being operation :: "'kind"
    and general :: "'kind \<Rightarrow> 'kind"
    and assigned :: "'kind \<Rightarrow> bool"
  assumes "general eternity = being \<and> general beauty = being \<and> general use = operation"
    "\<not> assigned being \<and> \<not> assigned operation"
    "\<forall> k. assigned k \<longrightarrow> assigned (general k)"
  shows "\<not> assigned eternity \<and> \<not> assigned beauty \<and> \<not> assigned use"
  using assms by metis

lemma the_words_on_account_of_in_augustines_triad_cannot_all_mean_formal_dependence_on_the_person_named:
  fixes father son :: "'person"
    and credited dependsFormally :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "credited father son"
    "\<not> dependsFormally father son"
  shows "(\<exists> a b. credited a b \<and> \<not> dependsFormally a b) \<and> \<not> (\<forall> a b. credited a b \<longrightarrow> dependsFormally a b)"
  using assms by blast

lemma two_attributions_of_power_in_scripture_exclude_treating_every_use_as_exclusive_to_the_father:
  fixes father son spirit :: "'person"
    and designated :: "'person \<Rightarrow> bool"
  assumes "designated son"
    "designated spirit"
    "son \<noteq> father \<and> spirit \<noteq> son"
  shows "(\<exists> p q. designated p \<and> designated q \<and> p \<noteq> q) \<and> \<not> (\<forall> p. designated p \<longrightarrow> p = father)"
  using assms by blast

lemma the_priority_of_the_final_cause_does_not_by_itself_assign_that_causal_relation_to_an_underived_person:
  fixes endCause personalOrigin :: "'kind"
    and first :: "'kind \<Rightarrow> bool"
  assumes "first endCause \<and> first personalOrigin"
    "endCause \<noteq> personalOrigin"
  shows "(\<exists> x y. first x \<and> first y \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. first x \<longrightarrow> first y \<longrightarrow> x = y)"
  using assms by blast

lemma perfect_resemblance_to_a_source_yields_a_personal_reference_if_it_exhausts_the_meaning_of_truth:
  fixes son father :: "'person"
    and trueName image :: "'person \<Rightarrow> bool"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "trueName son \<and> image son"
    "\<forall> p. image p \<longrightarrow> fromSource p father"
    "\<not> fromSource father father"
  shows "fromSource son father \<and> \<not> image father \<and> (trueName father \<longrightarrow> \<not> (\<forall> p. trueName p \<longrightarrow> image p))"
  using assms by blast

lemma taking_all_books_to_be_written_artifacts_would_give_the_book_a_personal_source:
  fixes book :: "'kind"
    and bookName artifact :: "'kind \<Rightarrow> bool"
    and writes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bookName book"
    "\<forall> x. bookName x \<longrightarrow> artifact x"
    "\<forall> x. artifact x \<longrightarrow> (\<exists> w. w \<noteq> x \<and> writes w x)"
  shows "artifact book \<and> (\<exists> w. w \<noteq> book \<and> writes w book)"
  using assms by blast

lemma the_demonstrative_would_force_one_person_to_be_all_three_only_if_it_must_pick_an_individual_person:
  fixes father son :: "'person"
    and selected :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "\<forall> p. selected p \<longrightarrow> p = father \<and> p = son"
  shows "\<not> (\<exists> p. selected p)"
  using assms by metis

lemma the_four_considerations_order_being_unity_active_power_and_the_relation_to_an_effect:
  fixes being unity power effects :: "'kind"
    and stage :: "'kind \<Rightarrow> nat"
  assumes "stage being < stage unity \<and> stage unity < stage power \<and> stage power < stage effects"
  shows "stage being < stage effects \<and> being \<noteq> effects \<and> unity \<noteq> power"
  using assms by auto

lemma eternity_resembles_the_fathers_lack_of_origin_without_withholding_eternity_from_the_son:
  fixes father son :: "'person"
    and present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and eternal born underived :: "'person \<Rightarrow> bool"
    and arises :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "underived father"
    "born son"
    "arises son father"
    "eternal son"
    "\<forall> p. eternal p \<longrightarrow> (\<forall> t. present p t)"
    "\<forall> p. underived p \<longrightarrow> \<not> born p"
  shows "(arises son father \<and> eternal son) \<and> \<not> (\<exists> t. present father t \<and> \<not> present son t) \<and> \<not> underived son"
  using the_sons_receiving_his_eternal_being_from_the_father_does_not_require_a_time_at_which_the_father_lacked_the_son[where father=father and son=son and existsAt=present and everlasting=eternal and born=born and unbegotten=underived and originatesFrom=arises] assms by blast

lemma integrity_proportion_and_clarity_supply_different_grounds_for_ascribing_beauty_to_the_son:
  fixes son :: "'person"
    and fullness exactImage expressedWord integrity proportion clarity beautiful :: "'person \<Rightarrow> bool"
  assumes "fullness son \<and> exactImage son \<and> expressedWord son"
    "\<forall> p. fullness p \<longrightarrow> integrity p"
    "\<forall> p. exactImage p \<longrightarrow> proportion p"
    "\<forall> p. expressedWord p \<longrightarrow> clarity p"
    "\<forall> p. beautiful p \<longleftrightarrow> integrity p \<and> proportion p \<and> clarity p"
  shows "beautiful son \<and> integrity son \<and> proportion son \<and> clarity son"
  using assms by blast

lemma a_faithful_image_can_be_beautiful_even_if_its_subject_is_ugly:
  fixes portrait sitter :: "'kind"
    and exactPortrayal :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and beautiful :: "'kind \<Rightarrow> bool"
  assumes "exactPortrayal portrait sitter"
    "\<forall> x y. exactPortrayal x y \<longrightarrow> beautiful x"
    "\<not> beautiful sitter"
  shows "beautiful portrait \<and> \<not> (\<forall> x y. exactPortrayal x y \<longrightarrow> beautiful x \<longrightarrow> beautiful y)"
  using assms by blast

lemma the_broader_use_of_use_contains_joyful_enjoyment_but_is_not_exhausted_by_it:
  fixes endGood means :: "'kind"
    and taken delights :: "'kind \<Rightarrow> bool"
    and enjoys :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. enjoys k \<longleftrightarrow> taken k \<and> delights k"
    "taken endGood \<and> delights endGood"
    "taken means \<and> \<not> delights means"
  shows "enjoys endGood \<and> (\<forall> k. enjoys k \<longrightarrow> taken k) \<and> \<not> (\<forall> k. taken k \<longrightarrow> enjoys k)"
  using assms by blast

lemma the_spirit_can_be_named_under_mutual_enjoyment_as_love_and_under_human_enjoyment_as_gift:
  fixes father son human :: "'person"
    and spirit :: "'kind"
    and joy :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and bestowed :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "joy father son spirit \<and> joy son father spirit"
    "bestowed spirit human"
    "human \<noteq> father \<and> human \<noteq> son"
  shows "(\<exists> g. joy father son g \<and> joy son father g \<and> bestowed g human) \<and> (\<exists> p. bestowed spirit p \<and> p \<noteq> father \<and> p \<noteq> son)"
  using mutual_joy_and_the_diffusion_of_a_gift_to_creatures_have_distinct_recipients_and_can_both_signify_the_one_spirit[where father=father and son=son and recipient=human and spirit=spirit and joyIn=joy and receivedBy=bestowed, OF assms] assms by blast

lemma absolute_unity_relational_equality_and_concord_of_two_require_different_personal_terms:
  fixes unity equality concord :: "'kind"
    and terms :: "'kind \<Rightarrow> nat"
  assumes "terms unity = 0"
    "terms equality = 1"
    "terms concord = 2"
  shows "terms unity < terms equality \<and> terms equality < terms concord \<and> unity \<noteq> concord"
  using assms by auto

lemma first_disclosure_of_reciprocal_equality_in_the_son_does_not_make_the_son_the_source_of_the_fathers_perfection:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equalIn derives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "\<forall> p q. nature p = nature q \<longrightarrow> equalIn p q"
    "derives son father"
    "\<not> derives father son"
  shows "(equalIn father son \<and> equalIn son father) \<and> \<not> (\<forall> p q. equalIn p q \<longrightarrow> derives p q)"
  using the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin[where father=father and son=son and nature=nature and equalInPerfection=equalIn and receivesFrom=derives] assms by blast

lemma a_shared_nature_and_a_named_bond_of_love_have_different_conditions_of_intelligibility:
  fixes father son spirit :: "'person"
    and full reduced :: "'kind"
    and represented :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and bond :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "represented full father \<and> represented full son \<and> represented full spirit"
    "represented reduced father \<and> represented reduced son \<and> \<not> represented reduced spirit"
    "\<forall> k. bond k father son \<longleftrightarrow> represented k father \<and> represented k son \<and> represented k spirit"
  shows "bond full father son \<and> \<not> bond reduced father son \<and> \<not> (\<forall> k. represented k father \<longrightarrow> represented k son \<longrightarrow> bond k father son)"
  using assms by blast

lemma power_wisdom_and_goodness_each_match_a_personal_property_and_correct_a_different_creaturely_comparison:
  fixes power wisdom goodness :: "'kind"
    and father son spirit :: "'person"
    and fits corrects manifests :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fits power father \<and> corrects power father"
    "fits wisdom son \<and> corrects wisdom son"
    "fits goodness spirit \<and> corrects goodness spirit"
    "\<forall> n p. fits n p \<or> corrects n p \<longrightarrow> manifests n p"
  shows "(manifests power father \<and> manifests wisdom son \<and> manifests goodness spirit) \<and> (\<exists> n p. fits n p \<and> corrects n p)"
  using assms by blast

lemma an_effect_called_a_powerful_deed_does_not_require_reassigning_the_capacity_which_produces_it:
  fixes capacity deed :: "'kind"
    and provides issuesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and namedPower :: "'kind \<Rightarrow> bool"
  assumes "provides capacity deed"
    "\<forall> p d. provides p d \<longrightarrow> issuesFrom d p"
    "deed \<noteq> capacity"
    "namedPower capacity \<and> namedPower deed"
  shows "issuesFrom deed capacity \<and> (\<exists> x y. namedPower x \<and> namedPower y \<and> x \<noteq> y) \<and> \<not> (\<forall> x. namedPower x \<longrightarrow> x = capacity)"
  using assms by blast

lemma excluding_material_causation_leaves_an_efficient_reading_of_from_in_the_creation_claim:
  fixes god effect :: "'kind"
    and material efficient fromClause :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromClause effect god"
    "\<forall> x y. fromClause x y \<longrightarrow> material y x \<or> efficient y x"
    "\<not> material god effect"
  shows "efficient god effect \<and> \<not> (\<forall> x y. fromClause x y \<longrightarrow> material y x)"
  using assms by blast

lemma the_personal_and_exemplary_readings_of_through_preserve_the_sons_agency:
  fixes son hammer art work :: "'kind"
    and through :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and receivesOrigin instrument exemplary :: "'kind \<Rightarrow> bool"
  assumes "through work son \<and> receivesOrigin son \<and> \<not> instrument son"
    "through work hammer \<and> instrument hammer"
    "through work art \<and> exemplary art"
  shows "(\<exists> x. through work x \<and> receivesOrigin x \<and> \<not> instrument x) \<and> (\<exists> x. through work x \<and> exemplary x) \<and> (\<exists> x. through work x \<and> instrument x) \<and> \<not> (\<forall> x. through work x \<longrightarrow> instrument x)"
  using assms by blast

lemma exemplary_presence_in_knowledge_and_preservation_in_goodness_supply_two_senses_of_containment:
  fixes effect :: "'kind"
    and son spirit :: "'person"
    and known preserved directed :: "'kind \<Rightarrow> bool"
    and illustratedBy :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "known effect"
    "preserved effect \<and> directed effect"
    "\<forall> x. known x \<longrightarrow> illustratedBy x son"
    "\<forall> x. preserved x \<longrightarrow> directed x \<longrightarrow> illustratedBy x spirit"
    "son \<noteq> spirit"
  shows "(illustratedBy effect son \<and> illustratedBy effect spirit) \<and> \<not> (\<forall> x p q. illustratedBy x p \<longrightarrow> illustratedBy x q \<longrightarrow> p = q)"
  using assms by blast

lemma each_persons_being_the_ultimate_end_excludes_making_personal_origin_a_motion_toward_an_unpossessed_end:
  fixes father son :: "'person"
    and fromPerson directedTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and ultimate :: "'person \<Rightarrow> bool"
  assumes "fromPerson son father"
    "ultimate son"
    "\<forall> p q. directedTo p q \<longrightarrow> \<not> ultimate p"
  shows "fromPerson son father \<and> \<not> directedTo son father \<and> \<not> (\<forall> p q. fromPerson p q \<longrightarrow> directedTo p q)"
  using assms by blast

lemma truth_in_intellect_or_thing_can_be_common_while_perfect_likeness_of_an_origin_is_personal:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and trueNature :: "'kind \<Rightarrow> bool"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "trueNature (nature son)"
    "imageOf son father"
    "\<forall> p. \<not> imageOf father p"
  shows "(trueNature (nature father) \<and> trueNature (nature son)) \<and> (\<exists> x. imageOf son x) \<and> \<not> (\<forall> p. trueNature (nature p) \<longrightarrow> (\<exists> x. imageOf p x))"
  using assms by metis

lemma the_book_of_life_names_knowledge_of_the_elect_without_requiring_an_external_scribe:
  fixes person :: "'kind"
    and chosen selected retained enrolled ink :: "'kind \<Rightarrow> bool"
    and byWriter :: "'kind \<Rightarrow> bool"
  assumes "chosen person"
    "\<forall> x. chosen x \<longrightarrow> selected x"
    "\<forall> x. selected x \<longrightarrow> retained x"
    "\<forall> x. retained x \<longrightarrow> enrolled x"
    "\<not> ink person"
    "\<forall> x. byWriter x \<longrightarrow> ink x"
  shows "(enrolled person \<and> \<not> byWriter person) \<and> \<not> (\<forall> x. enrolled x \<longrightarrow> byWriter x)"
  using the_analogy_of_a_conscript_roll_applies_to_remembered_selection_without_requiring_a_written_artifact[where person=person and predestined=chosen and chosen=selected and retained=retained and enrolled=enrolled and physicalInk=ink] assms by blast

lemma an_indefinite_he_who_is_and_a_relative_attached_to_the_begotten_subject_have_different_extensions:
  fixes father son :: "'person"
    and isDivine begotten liberates :: "'person \<Rightarrow> bool"
  assumes "isDivine father \<and> isDivine son"
    "begotten son \<and> \<not> begotten father"
    "liberates son"
  shows "(\<exists> p. isDivine p \<and> begotten p \<and> liberates p) \<and> \<not> (\<forall> p. isDivine p \<longrightarrow> begotten p)"
  using assms by blast

lemma grammatical_demonstration_can_pick_out_a_stone_or_a_donkey_as_well_as_a_person:
  fixes stone donkey deity :: "'kind"
    and demonstrable personal :: "'kind \<Rightarrow> bool"
  assumes "demonstrable stone \<and> demonstrable donkey \<and> demonstrable deity"
    "\<not> personal stone \<and> \<not> personal donkey"
  shows "demonstrable deity \<and> (\<exists> x. demonstrable x \<and> \<not> personal x) \<and> \<not> (\<forall> x. demonstrable x \<longrightarrow> personal x)"
  using assms by blast

end
