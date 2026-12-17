import Scholasticism.Aquinas.SpeechAndInstruction
import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments
import Scholasticism.Aquinas.TheSpeakerTheHearerAndTheRangeOfACommunityDisputed

namespace Aquinas.TheTeachingWordTheMotherInProverbsAndTheScopeOfAnOfficeDisputed

inductive ParentTeacher where | mother | father deriving DecidableEq
inductive ProverbReading where | aquinas | greek | hebrew deriving DecidableEq
def namesTeacher : ProverbReading → ParentTeacher → Bool
 | .aquinas, .mother | .hebrew, .father | .greek, _ => true
 | _, _ => false

/-- II-II.177.1, arg. 1. Augustine’s account of rhetoric mentions teaching, delighting, and moving the hearer. The objector concludes that a natural art excludes an additional gift. A hearer can understand the instruction without being moved to carry it out. Producing intelligibility therefore does not establish that all the stated ends have been attained. -/
theorem attaining_an_intelligible_utterance_by_rhetorical_art_does_not_secure_all_three_ends_of_teaching
    {E : Type}
    (intelligible moves fulfills : E → Prop)
    (speech : E)
    (art : intelligible speech)
    (unmoved : ¬ moves speech)
    (ends : ∀ e, fulfills e → moves e) :
    ∃ e, intelligible e ∧ ¬ fulfills e := Aquinas.SpeechAndInstruction.speaking_a_common_language_does_not_exhaust_the_gift_of_teaching intelligible moves fulfills speech art unmoved ends

/-- II-II.177.1, arg. 2. First Corinthians 4 contrasts the inflated speaker’s words with power. First Corinthians 2 ascribes manifestation of the Spirit to Paul’s preaching. Keeping those two referents distinct blocks a universal exclusion of the efficacy of speech. -/
theorem pauls_exclusion_of_boastful_eloquence_does_not_extend_to_every_spoken_act_of_teaching
    {E : Type}
    (eloquence preaching hasPower : E → Prop)
    (boast instruction : E)
    (criticized : eloquence boast ∧ ¬ hasPower boast)
    (witness : preaching instruction ∧ hasPower instruction) :
    instruction ≠ boast ∧ ¬ (∀ e, preaching e → ¬ hasPower e) := ⟨fun eq => criticized.2 (eq ▸ witness.2),fun all => all _ witness.1 witness.2⟩

/-- II-II.177.1, arg. 3. Gregory describes the word of truth being given or taken away according to conduct, while Romans 11 distinguishes grace from works. Aquinas reads the works as removing obstacles on either the speaker’s or the hearer’s side. In a logical comparison an unobstructed ungranted occasion suffices to disprove a general entitlement. The example tests the inference rather than asserting an unreported case in Gregory. -/
theorem the_removal_of_an_obstacle_does_not_establish_that_its_removal_earns_the_gift
    {E : Type}
    (clear received earned : E → Prop)
    (withholding grant : E)
    (twoOccasions : clear withholding ∧ ¬ received withholding)
    (grantGiven : clear grant ∧ received grant)
    (earnedReceives : ∀ e, earned e → received e) :
    (∃ e, clear e ∧ received e) ∧ ¬ (∀ e, clear e → earned e) := ⟨⟨grant,grantGiven⟩,fun all => twoOccasions.2 (earnedReceives _ (all _ twoOccasions.1))⟩

/-- II-II.177.1, arg. 4. The objection infers an additional gift of speech of faith because faith too must be expressed. Augustine distinguishes holding the faith oneself from the science by which one can instruct and defend. Lombard quotes this same passage of De Trinitate XIV.1.3 in III.35 c.1. Its distinction shows why the speaker’s ability to communicate the faith is a further question. -/
theorem possessing_the_faith_to_be_expressed_does_not_give_every_believer_the_special_competence_to_explain_and_defend_it
    {P : Type}
    (believer : P)
    (faithful discerns teaching instruct defend : P → Prop)
    (faith : faithful believer)
    (discernment : discerns believer)
    (distribution : ¬ teaching believer)
    (expertise : ∀ p, teaching p ↔ instruct p ∧ defend p) :
    (faithful believer ∧ discerns believer ∧ ¬ (instruct believer ∧ defend believer)) ∧ ¬ (∀ p, faithful p ∧ discerns p → teaching p) := Lombard.a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense believer faithful discerns teaching instruct defend faith discernment distribution expertise

/-- II-II.177.1, s. c.. Sirach 6:5 associates pleasant speech with the growth of friendship. The Latin cited in the counter speaks of a gracious tongue in a good person. The argument requires the further dependence of this goodness on grace. It does not establish a special public commission for every gracious speaker. -/
theorem sirachs_gracious_tongue_supplies_a_case_in_which_goodness_of_speech_serves_friendship
    {P : Type}
    (good gracious sustained : P → Prop)
    (speaker : P)
    (sirach : good speaker ∧ gracious speaker)
    (theology : ∀ p, good p → sustained p) :
    ∃ p, gracious p ∧ sustained p := ⟨speaker,sirach.2,theology _ sirach.1⟩

/-- II-II.177.1, ad 1. The reply says the Spirit can accomplish at a higher level what art can also do. The theorem identifies the specific insufficiency motivating that claim. Mere intelligibility leaves open the hearer’s response. Aquinas adds the Spirit’s inward motion as a theological premise. -/
theorem what_eloquence_can_achieve_in_one_respect_can_be_taken_up_under_a_higher_cause
    {E : Type}
    (intelligible moves fulfills : E → Prop)
    (speech : E)
    (art : intelligible speech)
    (unmoved : ¬ moves speech)
    (ends : ∀ e, fulfills e → moves e) :
    ∃ e, intelligible e ∧ ¬ fulfills e := attaining_an_intelligible_utterance_by_rhetorical_art_does_not_secure_all_three_ends_of_teaching intelligible moves fulfills speech art unmoved ends

/-- II-II.177.1, ad 2. Aquinas interprets 1 Corinthians 4 in the light of 1 Corinthians 2. Paul describes a preaching which manifests power and a boastful kind of eloquence which does not. Their different predicates set the scope of his criticism. -/
theorem the_qualification_about_human_eloquence_interprets_pauls_contrast_between_words_and_power
    {E : Type}
    (eloquence preaching hasPower : E → Prop)
    (boast instruction : E)
    (criticized : eloquence boast ∧ ¬ hasPower boast)
    (witness : preaching instruction ∧ hasPower instruction) :
    instruction ≠ boast ∧ ¬ (∀ e, preaching e → ¬ hasPower e) := pauls_exclusion_of_boastful_eloquence_does_not_extend_to_every_spoken_act_of_teaching eloquence preaching hasPower boast instruction criticized witness

/-- II-II.177.1, ad 3. Aquinas distinguishes the failure to confer a benefit because of an obstacle and the conditions that would directly earn it. The model makes the converse inference testable: removing the obstruction by itself does not entail earning the grant. -/
theorem removing_an_impediment_to_a_gift_differs_from_directly_meriting_its_conferral
    {E : Type}
    (clear received earned : E → Prop)
    (withholding grant : E)
    (twoOccasions : clear withholding ∧ ¬ received withholding)
    (grantGiven : clear grant ∧ received grant)
    (earnedReceives : ∀ e, earned e → received e) :
    (∃ e, clear e ∧ received e) ∧ ¬ (∀ e, clear e → earned e) := the_removal_of_an_obstacle_does_not_establish_that_its_removal_earns_the_gift clear received earned withholding grant twoOccasions grantGiven earnedReceives

/-- II-II.177.1, ad 4. The reply quotes Augustine on knowing how the faith can help the pious and be defended. That competence concerns the words of knowledge and wisdom already named. The proof draws on the distinction also preserved by Lombard between the object confessed and a special competence for communicating it. -/
theorem augustines_science_of_serving_faith_can_explain_why_no_third_kind_of_teaching_gift_is_named
    {P : Type}
    (believer : P)
    (faithful discerns teaching instruct defend : P → Prop)
    (faith : faithful believer)
    (discernment : discerns believer)
    (distribution : ¬ teaching believer)
    (expertise : ∀ p, teaching p ↔ instruct p ∧ defend p) :
    (faithful believer ∧ discerns believer ∧ ¬ (instruct believer ∧ defend believer)) ∧ ¬ (∀ p, faithful p ∧ discerns p → teaching p) := possessing_the_faith_to_be_expressed_does_not_give_every_believer_the_special_competence_to_explain_and_defend_it believer faithful discerns teaching instruct defend faith discernment distribution expertise

/-- II-II.177.2, arg. 1. Aquinas takes Proverbs 4:3–4 as a mother teaching her son. The Hebrew verbal form is masculine singular, rendered “he taught me” in the NABRE. The Septuagint uses a plural and includes the parents together. All three readings attest parental instruction. Whether this verse supports the mother specifically depends on the reading. The model concerns the grammatical witness in this line, not who could also have taught the child. -/
theorem the_readings_of_proverbs_agree_that_a_parent_teaches_but_differ_on_the_grammatical_witness_for_the_mother
:
    (∀ r, ∃ p, namesTeacher r p = true) ∧
      namesTeacher .aquinas .mother = true ∧ namesTeacher .greek .mother = true ∧
      namesTeacher .hebrew .mother = false := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro r
  cases r with
  | aquinas => exact ⟨.mother,rfl⟩
  | greek => exact ⟨.father,rfl⟩
  | hebrew => exact ⟨.father,rfl⟩

/-- II-II.177.2, arg. 2. The objection appeals to Deborah, Huldah, the daughters of Philip, and 1 Corinthians 11. Aquinas grants their prophetic illumination and distinguishes a public teaching office restricted by the rule he adopts. The restriction is an attributed historical premise, and the examples by themselves give the positive proposition about prophecy. -/
theorem a_prophetic_gift_attributed_to_a_woman_does_not_by_itself_identify_the_office_of_public_teacher
    {P : Type}
    (hasProphecy speaksByOffice : P → Prop)
    (prophetess : P)
    (witness : hasProphecy prophetess)
    (separateOffice : ¬ speaksByOffice prophetess) :
    ¬ (∀ p, hasProphecy p → speaksByOffice p) := fun all => separateOffice (all _ witness)

/-- II-II.177.2, arg. 3. First Peter 4 tells recipients to minister to one another. Aquinas considers the possibility of fulfilling that duty by private teaching. Supplying an effective household lesson constructs the existential witness without assuming a general authorization to address an assembly. -/
theorem a_family_teachers_means_of_serving_others_can_satisfy_a_general_charge_to_share_a_gift
    {P A : Type}
    (instructs : P → A → Prop)
    (benefits household : A → Prop)
    (teacher : P)
    (lesson : A)
    (privateInstruction : instructs teacher lesson ∧ household lesson)
    (service : ∀ p a, instructs p a → household a → benefits a) :
    ∃ a, instructs teacher a ∧ household a ∧ benefits a := ⟨lesson,privateInstruction.1,privateInstruction.2,service _ _ privateInstruction.1 privateInstruction.2⟩

/-- II-II.177.2, s. c.. Aquinas invokes 1 Corinthians 14 and 1 Timothy 2 for a restriction on official public instruction. His own body to this article explicitly allows a private teaching gift in a woman. With the authorization rule attributed to his account, the two statements have distinct ranges. -/
theorem the_two_pauline_texts_about_public_assemblies_do_not_remove_the_private_teaching_aquinas_concedes
    {P : Type}
    (hasGift commissioned mayAddress : P → Prop)
    (teacher : P)
    (privateGift : hasGift teacher)
    (restriction : ¬ commissioned teacher)
    (officeRule : ∀ p, mayAddress p → commissioned p) :
    ∃ p, hasGift p ∧ ¬ mayAddress p := Aquinas.SpeechAndInstruction.a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction hasGift commissioned mayAddress teacher privateGift restriction officeRule

/-- II-II.177.2, ad 1. Aquinas’s reply places the instruction in a family. His maternal reading and the Greek reading both supply the mother as a teacher. The masculine-singular Hebrew witness alone supplies the father. The article’s broader distinction between private instruction and an ecclesial office is independent of identifying this parent. -/
theorem the_maternal_reading_contributes_a_private_teacher_while_the_hebrew_reading_alone_does_not_name_her
:
    namesTeacher .aquinas .mother = true ∧ namesTeacher .greek .mother = true ∧
      namesTeacher .hebrew .mother = false :=
  the_readings_of_proverbs_agree_that_a_parent_teaches_but_differ_on_the_grammatical_witness_for_the_mother.2

/-- II-II.177.2, ad 2. The reply joins renewal in the divine image, Colossians 3:10–11, to the male-and-female wording of Galatians 3:28. Aquinas expressly applies the resulting equality to prophetic illumination. His separate institutional premise concerning public instruction does not follow from either phrase. -/
theorem the_illumination_attested_for_the_prophetesses_is_distinct_from_the_rule_aquinas_applies_to_a_public_office
    {P : Type}
    (hasProphecy speaksByOffice : P → Prop)
    (prophetess : P)
    (witness : hasProphecy prophetess)
    (separateOffice : ¬ speaksByOffice prophetess) :
    ¬ (∀ p, hasProphecy p → speaksByOffice p) := a_prophetic_gift_attributed_to_a_woman_does_not_by_itself_identify_the_office_of_public_teacher hasProphecy speaksByOffice prophetess witness separateOffice

/-- II-II.177.2, ad 3. The reply explains how a woman can communicate what she has received despite the limit Aquinas places on public instruction. A private lesson that benefits a listener meets the stated charge to serve. No empirical claim about women’s intellectual ability is used. -/
theorem a_private_lesson_can_put_a_gift_for_wisdom_or_knowledge_at_the_service_of_another
    {P A : Type}
    (instructs : P → A → Prop)
    (benefits household : A → Prop)
    (teacher : P)
    (lesson : A)
    (privateInstruction : instructs teacher lesson ∧ household lesson)
    (service : ∀ p a, instructs p a → household a → benefits a) :
    ∃ a, instructs teacher a ∧ household a ∧ benefits a := a_family_teachers_means_of_serving_others_can_satisfy_a_general_charge_to_share_a_gift instructs benefits household teacher lesson privateInstruction service

end Aquinas.TheTeachingWordTheMotherInProverbsAndTheScopeOfAnOfficeDisputed
