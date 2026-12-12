import Scholasticism.Aquinas.SolicitudeOmissionAndTheGravityOfNegligenceDisputed
import Scholasticism.Aquinas.PrudenceAndItsCounterfeits

namespace Aquinas.ApparentPrudenceEndsAndTruthfulnessDisputed

/-- II-II.55.1, arg. 1. The objection treats every qualified designation as an instance of the true virtue over which its praise extends. -/
theorem the_argument_from_the_nobility_of_prudence_assumes_a_qualified_use_of_its_name_inherits_the_virtues_praise
    {H : Type}
    (namedPrudent trueVirtue sinful : H → Prop)
    (carnalPrudence : H)
    (nameGiven : namedPrudent carnalPrudence)
    (extension : ∀ h, namedPrudent h → trueVirtue h)
    (praise : ∀ h, trueVirtue h → ¬ sinful h) :
    ¬ sinful carnalPrudence := praise carnalPrudence (extension carnalPrudence nameGiven)

/-- II-II.55.1, arg. 2. The objection reads Ephesians on love of one’s flesh as giving all possible orderings to bodily goods the same permissibility. -/
theorem licensing_love_of_the_body_licenses_its_status_as_ultimate_only_under_a_further_principle
    {G : Type}
    (mayLove mayMakeUltimate : G → Prop)
    (bodilyGood : G)
    (ephesians : mayLove bodilyGood)
    (unrestricted : ∀ g, mayLove g → mayMakeUltimate g) :
    mayMakeUltimate bodilyGood := unrestricted bodilyGood ephesians

/-- II-II.55.1, arg. 3. The objection argues that absence of a parallel name for one temptation should exclude the name carnal prudence as well. -/
theorem the_objection_from_the_names_of_temptations_assumes_symmetry_among_corresponding_habit_names
    {T : Type}
    (hasPrudenceName : T → Prop)
    (flesh devil : T)
    (absence : ¬ hasPrudenceName devil)
    (symmetry : hasPrudenceName flesh → hasPrudenceName devil) :
    ¬ hasPrudenceName flesh := fun h => absence (symmetry h)

/-- II-II.55.1, s. c.. Romans 8 supplies the characterization of carnal prudence, while Wisdom 14 supplies the premise that the relevant enmity arises from iniquity. -/
theorem the_reading_of_romans_and_wisdom_links_enmity_toward_god_with_iniquity
    {H : Type}
    (inimical sinful : H → Prop)
    (carnalPrudence : H)
    (romans : inimical carnalPrudence)
    (wisdom : ∀ h, inimical h → sinful h) :
    sinful carnalPrudence := wisdom carnalPrudence romans

/-- II-II.55.1, ad 1. The reply draws a linguistic distinction between prudentia properly praising a virtue and the extended name derived from provision for an end. -/
theorem a_qualified_name_may_refer_to_forethought_ordered_to_a_bad_end_without_ascribing_the_full_virtue
    {H : Type}
    (forethought orderedToBad trueVirtue : H → Prop)
    (apparentPrudence : H)
    (application : forethought apparentPrudence ∧ orderedToBad apparentPrudence)
    (praise : ∀ h, trueVirtue h → ¬ orderedToBad h) :
    forethought apparentPrudence ∧ ¬ trueVirtue apparentPrudence := ⟨application.1, fun h => praise apparentPrudence h application.2⟩

/-- II-II.55.1, ad 2. Aquinas expressly refers bodily goods to the good of the soul. The earlier proof concerning bodily goods excludes finality under this instrumental relation. -/
theorem the_instrumental_order_of_the_bodily_good_is_compatible_with_loving_it_and_excludes_its_finality_in_that_respect
    {G : Type}
    (subordinate : G → G → Prop)
    (bodily operation : G → Prop)
    (bodyGood : G)
    (body : bodily bodyGood)
    (instruments : ∀ b, bodily b → ∃ act, operation act ∧ subordinate b act) :
    ¬ Aquinas.MoralCandidates.Final subordinate bodyGood := Aquinas.MoralCandidates.bodily_goods_instrumental subordinate bodily operation instruments body

/-- II-II.55.1, ad 3. Aquinas distinguishes the personal source of suggestion from the apparent good pursued as an end. Thus naming a habit by its end does not extend automatically to the suggester. -/
theorem a_suggestion_and_the_good_proposed_by_it_have_different_relations_to_prudential_language
    {E : Type}
    (suggests proposedAsEnd : E → Prop)
    (suggester worldlyGood : E)
    (source : suggests suggester ∧ ¬ proposedAsEnd suggester)
    (object : proposedAsEnd worldlyGood) :
    suggests suggester ∧ proposedAsEnd worldlyGood ∧ suggester ≠ worldlyGood := ⟨source.1, object, fun h => source.2 (h ▸ object)⟩

/-- II-II.55.2, arg. 1. The objection reads the lack of subjection spoken of in Romans as contemptuous rebellion and applies the general gravity assigned to it. -/
theorem taking_romans_as_describing_a_contemptuous_rebellion_yields_the_grave_case
    {H : Type}
    (notSubject contemptuous mortal : H → Prop)
    (carnalPrudence : H)
    (romans : notSubject carnalPrudence)
    (reading : ∀ h, notSubject h → contemptuous h)
    (gravity : ∀ h, contemptuous h → mortal h) :
    mortal carnalPrudence := gravity carnalPrudence (reading carnalPrudence romans)

/-- II-II.55.2, arg. 2. The objector treats failure of submission to divine law as excluding subsequent repentance by the person and then classifies the fault as against the Spirit. -/
theorem the_argument_for_irremissibility_requires_transferring_the_habits_incompatibility_to_every_future_state_of_its_bearer
    {P : Type}
    (presentlyResists canConvert againstSpirit : P → Prop)
    (person : P)
    (given : presentlyResists person)
    (persistence : ∀ p, presentlyResists p → ¬ canConvert p)
    (interpretation : ∀ p, ¬ canConvert p → againstSpirit p) :
    againstSpirit person := interpretation person (persistence person given)

/-- II-II.55.2, arg. 3. The objection assumes that the rank of a virtue alone settles the gravity of every fault bearing any opposition to it. -/
theorem the_objection_from_rank_transfers_the_dignity_of_prudence_to_the_gravity_of_every_act_opposed_to_it
    {H A : Type}
    (principal : H → Prop)
    (opposes : A → H → Prop)
    (grave : A → Prop)
    (prudence : H)
    (act : A)
    (dignity : principal prudence)
    (opposition : opposes act prudence)
    (transfer : ∀ a h, principal h → opposes a h → grave a) :
    grave act := transfer act prudence dignity opposition

/-- II-II.55.2, s. c.. The contrary treats caution in bodily care as a mitigating feature and applies its claim that such a feature does not confer mortal gravity by itself. -/
theorem a_moderating_aspect_of_bodily_care_does_not_by_itself_establish_mortal_gravity
    {A : Type}
    (mitigates ofItselfMortal : A → Prop)
    (care : A)
    (circumstance : mitigates care)
    (criterion : ∀ a, mitigates a → ¬ ofItselfMortal a) :
    ¬ ofItselfMortal care := criterion care circumstance

/-- II-II.55.2, ad 1. The reply restricts Romans to the ruling end of the whole life. The earlier theorem on the completeness of the ultimate end excludes an independent divine end outside that proposed finality. -/
theorem making_bodily_good_an_independent_ultimate_end_excludes_another_ultimate_good_outside_it
    {G : Type}
    (ultimate desired : G → Prop)
    (within : G → G → Prop)
    (bodilyGood divineGood : G)
    (pursued : ∀ g, ultimate g → desired g)
    (complete : ∀ g, ultimate g → ∀ x, desired x → within x g)
    (rulingEnd : ultimate bodilyGood)
    (outside : ¬ within divineGood bodilyGood) :
    ¬ ultimate divineGood := Aquinas.MoralLastEnd.no_independent_last_ends ultimate desired within pursued complete rulingEnd outside

inductive DispositionTime where
  | earlier | later
  deriving DecidableEq

/-- II-II.55.2, ad 2. The same subject can occupy contrary states successively. -/
theorem incompatibility_of_a_disposition_with_submission_does_not_imply_the_bearer_cannot_change :
    ∃ resisting receptive : DispositionTime → Prop,
      (∀ t, resisting t → ¬ receptive t) ∧ resisting .earlier ∧ receptive .later := by
  refine ⟨fun t => t = .earlier, fun t => t = .later, ?_, rfl, rfl⟩
  intro t hFirst hLast
  cases hFirst.symm.trans hLast

/-- II-II.55.2, ad 3. The reply distinguishes a grave opposition in a principal respect from disorders in lesser matters. A case of the latter kind witnesses failure of the universal inference. -/
theorem opposition_to_prudence_admits_degrees_when_the_order_of_the_whole_life_is_not_altered_in_every_case
    {A : Type}
    (disordered grave : A → Prop)
    (lesserFault : A)
    (lesser : disordered lesserFault ∧ ¬ grave lesserFault) :
    ¬ (∀ a, disordered a → grave a) := fun h => lesser.2 (h lesserFault lesser.1)

/-- II-II.55.3, arg. 1. The objector uses scriptural commendation and excludes commendation of a sin, presuming that the word carries its unfavorable sense here. -/
theorem the_objection_from_proverbs_presumes_that_the_craftiness_commended_to_the_young_has_the_same_sense_as_the_moral_fault
    {H : Type}
    (commended moralFault : H → Prop)
    (sagacity : H)
    (proverbs : commended sagacity)
    (authority : ∀ h, commended h → ¬ moralFault h) :
    ¬ moralFault sagacity := authority sagacity proverbs

/-- II-II.55.3, arg. 2. The objector considers the two possibilities for an end and denies a special fault beyond these categories under an assumption about each branch. -/
theorem dividing_only_by_the_goodness_of_the_end_can_exclude_another_fault_only_if_the_means_make_no_independent_difference
    {A : Type}
    (goodEnd specialFault : A → Prop)
    (act : A)
    (exhaustive : goodEnd act ∨ ¬ goodEnd act)
    (goodBranch : goodEnd act → ¬ specialFault act)
    (badBranch : ¬ goodEnd act → ¬ specialFault act) :
    ¬ specialFault act := exhaustive.elim goodBranch badBranch

/-- II-II.55.3, arg. 3. Gregory’s account of worldly wisdom includes deception. The objector treats inclusion of this behavior as erasing a difference of species. -/
theorem overlap_between_worldly_prudence_and_cunning_identifies_them_only_if_a_common_instance_is_sufficient_for_identity
    {H A : Type}
    (includesAct : H → A → Prop)
    (worldlyPrudence cunning : H)
    (dishonestAct : A)
    (gregory : includesAct worldlyPrudence dishonestAct)
    (instanceOfCunning : includesAct cunning dishonestAct)
    (identification : ∀ x y a, includesAct x a → includesAct y a → x = y) :
    worldlyPrudence = cunning := identification worldlyPrudence cunning dishonestAct gregory instanceOfCunning

/-- II-II.55.3, s. c.. The text renounces cunning together with corrupting the divine word. The selected inference concerns the unfavorable sense of the word in Paul’s description. -/
theorem pauls_renunciation_of_cunning_in_second_corinthians_supplies_its_unfavorable_moral_use
    {H : Type}
    (renouncedByPaul morallyDisapproved : H → Prop)
    (cunning : H)
    (corinthians : renouncedByPaul cunning)
    (moralReading : ∀ h, renouncedByPaul h → morallyDisapproved h) :
    morallyDisapproved cunning := moralReading cunning corinthians

/-- II-II.55.3, ad 1. Aquinas appeals to Augustine regarding the transferred use of astutia, allowing Proverbs’ commendation and Paul’s renunciation to concern different referents. -/
theorem one_term_can_have_a_favorable_extended_use_and_an_unfavorable_proper_use_in_different_texts
    {H : Type}
    (commended : H → Prop)
    (proverbsUse paulineUse : H)
    (favorable : commended proverbsUse)
    (unfavorable : ¬ commended paulineUse) :
    proverbsUse ≠ paulineUse := fun h => unfavorable (h ▸ favorable)

/-- II-II.55.3, ad 2. The reply applies the distinction of end and means already proved in the body. The result is independent of a practical description of the false means. -/
theorem a_good_end_does_not_remove_the_moral_defect_of_false_means
    {A : Type}
    (goodEnd falseMeans soundPractice : A → Prop)
    (course : A)
    (purpose : goodEnd course)
    (means : falseMeans course)
    (rectitude : ∀ a, soundPractice a → ¬ falseMeans a) :
    goodEnd course ∧ ¬ soundPractice course := Aquinas.PrudenceAndItsCounterfeits.a_bad_end_and_false_means_are_independent_sources_of_misjudgment goodEnd falseMeans soundPractice course purpose means rectitude

/-- II-II.55.3, ad 3. The reply interprets worldly prudence as a broad heading embracing counterfeit prudence. A broader class can include the narrower without coextension. -/
theorem gregorys_broad_description_can_include_cunning_without_making_every_counterfeit_of_prudence_that_specific_fault
    {A : Type}
    (worldlyPrudence cunning : A → Prop)
    (otherCase : A)
    (inclusion : ∀ a, cunning a → worldlyPrudence a)
    (distinctCase : worldlyPrudence otherCase ∧ ¬ cunning otherCase) :
    (∀ a, cunning a → worldlyPrudence a) ∧ ¬ (∀ a, worldlyPrudence a → cunning a) := ⟨inclusion, fun h => distinctCase.2 (h otherCase distinctCase.1)⟩

/-- II-II.55.4, arg. 1. The objector reads Second Corinthians 12 as ascribing deceit to a person identified as perfect and uses that as a counterexample to treating every such occurrence as mortal. -/
theorem taking_pauls_language_literally_as_an_example_of_his_own_deceit_would_undermine_an_unqualified_exclusion
    {P : Type}
    (calledDeceitful mortalFault : P → Prop)
    (paul : P)
    (citationAsRead : calledDeceitful paul)
    (presumedIntegrity : ¬ mortalFault paul) :
    ¬ (∀ p, calledDeceitful p → mortalFault p) := fun h => presumedIntegrity (h paul citationAsRead)

/-- II-II.55.4, arg. 2. The objection takes a difference of immediate subject from the Psalm’s reference to speech and from the rational seat of cunning. -/
theorem restricting_deceit_to_spoken_signs_and_cunning_to_reason_excludes_connection_only_if_intention_and_expression_cannot_be_related
    {A : Type}
    (verbal rational connectedToCunning : A → Prop)
    (utterance : A)
    (psalm : verbal utterance)
    (restriction : ∀ a, verbal a → ¬ rational a)
    (identityAssumption : ∀ a, connectedToCunning a → rational a) :
    ¬ connectedToCunning utterance := fun h => restriction utterance psalm (identityAssumption utterance h)

/-- II-II.55.4, arg. 3. The objection notes that planning a wrong need not involve cunning and supposes that the text applies the name deceit to every such case. -/
theorem the_objection_from_proverbs_infers_a_counterexample_only_if_every_wrong_intention_counts_as_deceit
    {A : Type}
    (intendsWrong deceit cunning : A → Prop)
    (act : A)
    (otherWrong : intendsWrong act ∧ ¬ cunning act)
    (proverbReading : ∀ a, intendsWrong a → deceit a) :
    ¬ (∀ a, deceit a → cunning a) := fun h => otherWrong.2 (h act (proverbReading act otherWrong.1))

/-- II-II.55.4, s. c.. The opposing claim concerns the common moral end Paul ascribes to the practices. -/
theorem ephesians_places_intention_to_mislead_within_the_moral_description_shared_by_deceit_and_cunning
    {H E : Type}
    (directedToward : H → E → Prop)
    (cunning deceit : H)
    (error : E)
    (ephesians : directedToward cunning error)
    (secondDescription : directedToward deceit error) :
    ∃ e, directedToward cunning e ∧ directedToward deceit e := ⟨error, ephesians, secondDescription⟩

/-- II-II.55.4, ad 1. The reply allows an extended sense paralleling the earlier distinction between uses of cunning. -/
theorem the_extended_use_of_deceit_in_a_text_need_not_be_the_moral_description_of_a_deliberately_dishonest_act
    {H : Type}
    (calledDeceit morallyDishonest : H → Prop)
    (extendedUse : H)
    (denomination : calledDeceit extendedUse)
    (qualification : ¬ morallyDishonest extendedUse) :
    ¬ (∀ h, calledDeceit h → morallyDishonest h) := fun h => qualification (h extendedUse denomination)

/-- II-II.55.4, ad 2. Aquinas distinguishes an outward sign from the inward intention considered under the same moral description, while assigning the relevant passages to each. -/
theorem the_psalm_and_sirach_allow_different_uses_of_the_word_deceit_about_signs_and_inward_intention
    {A : Type}
    (calledDeceit inward : A → Prop)
    (expression intention : A)
    (psalm : calledDeceit expression ∧ ¬ inward expression)
    (sirach : calledDeceit intention ∧ inward intention) :
    calledDeceit expression ∧ calledDeceit intention ∧ expression ≠ intention := ⟨psalm.1, sirach.1, fun h => psalm.2 (h ▸ sirach.2)⟩

/-- II-II.55.4, ad 3. The reply acknowledges that an overt wrong can occur without deceit. The formal claim distinguishes an instance of overlapping fault from universal coextension. -/
theorem a_frequent_connection_between_wrongdoing_and_deceit_is_compatible_with_exceptions
    {A : Type}
    (wrongdoing deceit : A → Prop)
    (deceptive openWrong : A)
    (overlap : wrongdoing deceptive ∧ deceit deceptive)
    (exceptionCase : wrongdoing openWrong ∧ ¬ deceit openWrong) :
    (∃ a, wrongdoing a ∧ deceit a) ∧ ¬ (∀ a, wrongdoing a → deceit a) := ⟨⟨deceptive, overlap⟩, fun h => exceptionCase.2 (h openWrong exceptionCase.1)⟩

end Aquinas.ApparentPrudenceEndsAndTruthfulnessDisputed
