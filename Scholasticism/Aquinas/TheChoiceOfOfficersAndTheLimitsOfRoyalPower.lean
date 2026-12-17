import Scholasticism.Aquinas.MoralJudicialReasons
import Scholasticism.Aquinas.TheDurationOfAnEnactmentAndTheFourCivilRelations

namespace Aquinas.TheChoiceOfOfficersAndTheLimitsOfRoyalPower

/-- I-II.105.1, arg. 1. The objection cites a precise number from Numbers 11:16, alongside Exodus and Deuteronomy. It infers deficient legislation from the absence of a stated human rule for choosing the highest officer. -/
theorem the_seventy_elders_commanded_in_numbers_belong_to_the_case_of_subordinate_officers_and_supply_no_selection_rule_for_the_chief
    {O : Type}
    (elder chief : O)
    (prescribedByHumanRule supreme : O → Prop)
    (total : Nat)
    (sufficient : Prop)
    (numbers : total = 70)
    (provisions : prescribedByHumanRule elder ∧ ¬ prescribedByHumanRule chief)
    (principal : supreme chief)
    (criterion : sufficient → (∀ p, supreme p → prescribedByHumanRule p)) :
    total = 70 ∧ elder ≠ chief ∧ ¬ sufficient := by
  exact ⟨numbers,fun eq => provisions.2 (eq ▸ provisions.1),fun h => provisions.2 (criterion h chief principal)⟩

/-- I-II.105.1, ad 1. Numbers 27 names Joshua after Moses asks God to provide a shepherd. The same distinction explains the provision that the king chosen must be the one God will choose. -/
theorem joshuas_divine_appointment_can_supply_a_chief_with_no_ordinary_human_rule_designating_the_successor
    {P : Type}
    (joshua : P)
    (designatedByGod namedByHumanRule appointedChief : P → Prop)
    (succession : designatedByGod joshua ∧ ¬ namedByHumanRule joshua)
    (provision : ∀ p, designatedByGod p → appointedChief p) :
    (appointedChief joshua ∧ ¬ namedByHumanRule joshua) ∧ ¬ (∀ p, appointedChief p → namedByHumanRule p) := by
  have h := provision joshua succession.1
  exact ⟨⟨h,succession.2⟩,fun all => succession.2 (all joshua h)⟩

/-- I-II.105.1, arg. 2. Aquinas’s objector combines a Platonic maxim, the unity of divine government, and the conditional permission of Deuteronomy 17. Such a permission is insufficient only if a king was owed unconditionally. -/
theorem the_objection_from_a_single_divine_ruler_to_a_compulsory_king_adds_an_imitation_premise_and_an_unconditional_standard_of_what_is_best
    {R : Type}
    (kingship : R)
    (resemblesDivineRule best unconditionallyRequired : R → Prop)
    (analogy : resemblesDivineRule kingship)
    (ranking : ∀ r, resemblesDivineRule r → best r)
    (maxim : ∀ r, best r → unconditionallyRequired r) :
    best kingship ∧ unconditionallyRequired kingship := by
  have h := ranking kingship analogy
  exact ⟨h,maxim kingship h⟩

/-- I-II.105.1, ad 2. The reply conditions kingship’s excellence on its remaining uncorrupted. Deuteronomy 17 adds limits on royal accumulation and a duty to read the law. The conditional argument does not require Aquinas’s collective characterization of Jews. -/
theorem a_single_governor_charged_with_care_and_a_king_given_full_power_do_not_impose_the_same_test_of_virtue
    {R : Type}
    (judge king : R)
    (leads hasFullPower exposedToTyranny constrained readsLaw : R → Prop)
    (office : leads judge ∧ ¬ hasFullPower judge)
    (kingship : leads king ∧ hasFullPower king)
    (hazard : ∀ r, hasFullPower r → exposedToTyranny r)
    (deuteronomy : ∀ r, hasFullPower r → constrained r ∧ readsLaw r) :
    (leads judge ∧ leads king ∧ judge ≠ king) ∧ (exposedToTyranny king ∧ constrained king ∧ readsLaw king) ∧ ¬ (∀ r, leads r → hasFullPower r) := by
  exact ⟨⟨office.1,kingship.1,fun eq => office.2 (eq ▸ kingship.2)⟩,⟨hazard king kingship.2,deuteronomy king kingship.2⟩,fun all => office.2 (all judge office.1)⟩

/-- I-II.105.1, arg. 3. Matthew 12 and the history of the divided kingdom supply the claimed harm. The narrated action of Ahijah introduces the separate question of how divine authority is related to that harm. -/
theorem the_prediction_of_a_divided_kingdom_conflicts_with_a_rule_that_all_authorized_events_must_be_directly_advantageous_to_the_people
    {E : Type}
    (division : E)
    (announcedByProphet dividesKingdom ruinsUnity directlyBenefits : E → Prop)
    (kings : announcedByProphet division ∧ dividesKingdom division)
    (matthew : ∀ e, dividesKingdom e → ruinsUnity e)
    (loss : ∀ e, ruinsUnity e → ¬ directlyBenefits e) :
    announcedByProphet division ∧ ¬ (∀ e, announcedByProphet e → directlyBenefits e) := ⟨kings.1,fun all => loss division (matthew division kings.2) (all division kings.1)⟩

/-- I-II.105.1, ad 3. The reply interprets 1 Kings 11 by Hosea 8 and 13. A judicial response to previous dissension and the institution of a beneficial order have different ends. -/
theorem the_division_given_as_a_penalty_after_dissent_can_appear_in_providence_without_becoming_a_norm_for_a_peoples_further_prosperity
    {E : Type}
    (split : E)
    (responseToDissent penalty permitted desiredForProsperity : E → Prop)
    (david : responseToDissent split)
    (judgmentDatum : ∀ e, responseToDissent e → penalty e)
    (providence : ∀ e, penalty e → permitted e)
    (qualification : ¬ desiredForProsperity split) :
    (penalty split ∧ permitted split) ∧ ¬ (∀ e, permitted e → desiredForProsperity e) := by
  have p := judgmentDatum split david
  have allowed := providence split p
  exact ⟨⟨p,allowed⟩,fun all => qualification (all split allowed)⟩

/-- I-II.105.1, arg. 4. Hebrews 5 concerns service in divine matters; tithes and first fruits support priests. Exodus 23 forbids corrupting gifts, which introduces a restriction on officials without itself creating an income entitlement. -/
theorem the_analogy_between_religious_and_civil_ministers_implies_the_same_public_maintenance_only_if_their_offices_share_a_financing_rule
    {P : Type}
    (priest magistrate : P)
    (servesCommunity givenSupport mayTakeBribe : P → Prop)
    (ministries : servesCommunity priest ∧ servesCommunity magistrate)
    (tithe : givenSupport priest)
    (exodus : ¬ mayTakeBribe magistrate)
    (parity : ∀ x y, servesCommunity x → servesCommunity y → givenSupport x → givenSupport y) :
    givenSupport magistrate ∧ ¬ mayTakeBribe magistrate := ⟨parity priest magistrate ministries.1 ministries.2 tithe,exodus⟩

/-- I-II.105.1, ad 4. Aquinas distinguishes landed holdings of those chosen from the population and maintenance of a hereditary religious office. He connects limits on wealth with the danger of competition for the rewards of office. -/
theorem a_judge_drawn_from_landholding_families_can_have_a_livelihood_without_the_hereditary_ministers_special_allocation
    {P : Type}
    (priest governor : P)
    (hereditaryOffice ownsProperty specialAllocation supported : P → Prop)
    (tribe : hereditaryOffice priest)
    (tithes : ∀ p, hereditaryOffice p → specialAllocation p)
    (land : ownsProperty governor ∧ ¬ specialAllocation governor)
    (livelihood : ∀ p, ownsProperty p ∨ specialAllocation p → supported p) :
    (supported priest ∧ supported governor) ∧ (specialAllocation priest ∧ ¬ specialAllocation governor) ∧ ¬ (∀ p, supported p → specialAllocation p) := by
  have tithe := tithes priest tribe
  have civil := livelihood governor (Or.inl land.1)
  exact ⟨⟨livelihood priest (Or.inr tithe),civil⟩,⟨tithe,land.2⟩,fun all => land.2 (all governor civil)⟩

/-- I-II.105.1, arg. 5. The objection reads the right of the king in 1 Samuel 8 as a divine conferral of what is described. The reply disputes just that reading. -/
theorem reading_samuels_description_of_exaction_as_a_grant_of_right_makes_the_supposed_institution_license_a_mark_of_tyranny
    {A : Type}
    (royalExaction : A)
    (describedAsRoyalRight treatsPeopleAsServants authorized tyrannical : A → Prop)
    (samuel : describedAsRoyalRight royalExaction ∧ treatsPeopleAsServants royalExaction)
    (reading : ∀ a, describedAsRoyalRight a → authorized a)
    (corruption : ∀ a, treatsPeopleAsServants a → tyrannical a) :
    (authorized royalExaction ∧ tyrannical royalExaction) ∧ (∃ a, authorized a ∧ tyrannical a) := by
  have h := reading royalExaction samuel.1
  have t := corruption royalExaction samuel.2
  exact ⟨⟨h,t⟩,royalExaction,h,t⟩

/-- I-II.105.1, ad 5. A prediction intended to deter can report a usurpation. A ruler’s taking resources for a true common good is a different normative case. The two can share an outward description. -/
theorem samuels_warning_about_exaction_and_an_allocation_for_the_common_good_do_not_license_the_same_inference_from_the_act_described
    {A : Type}
    (oppression service : A)
    (takesResources warnedUsurpation servesCommonGood authorized : A → Prop)
    (forecast : takesResources oppression ∧ warnedUsurpation oppression)
    (office : takesResources service ∧ servesCommonGood service)
    (unjust : ∀ a, warnedUsurpation a → ¬ authorized a)
    (lawful : ∀ a, servesCommonGood a → authorized a) :
    (takesResources oppression ∧ ¬ authorized oppression) ∧ (takesResources service ∧ authorized service) ∧ ¬ (∀ a, takesResources a → authorized a) := by
  have bad := unjust oppression forecast.2
  have good := lawful service office.2
  exact ⟨⟨forecast.1,bad⟩,⟨office.1,good⟩,fun all => bad (all oppression forecast.1)⟩

/-- I-II.105.1, s. c.. Numbers 24:5 supplies Balaam’s praise of tents. A political application requires a premise connecting the ordered beauty of a people with well-appointed rulers. -/
theorem the_praise_of_israels_tents_in_numbers_supports_a_claim_about_their_rulers_through_an_interpretation_of_the_beauty_of_the_camp
    {C : Type}
    (israel : C)
    (praisedTents publicOrder officersWellAppointed : C → Prop)
    (balaam : praisedTents israel)
    (politicalReading : ∀ c, praisedTents c → publicOrder c)
    (governance : ∀ c, publicOrder c → officersWellAppointed c) :
    publicOrder israel ∧ officersWellAppointed israel := by
  have h := politicalReading israel balaam
  exact ⟨h,governance israel h⟩

/-- I-II.105.1, co.. The power of the people includes their eligibility and their participation in choosing. Numbers 11 supplies seventy to be gathered in the first objection; the main answer reports seventy-two as chosen, alongside Deuteronomy 1:15 on qualities. The numerical difference alone does not identify the men counted. -/
theorem the_mixed_constitution_restores_two_senses_of_popular_participation_and_compares_two_distinct_numerals_in_the_sources
    {C : Type}
    (polity : C)
    (head elders chosenFromPeople chosenByPeople popular mixed : C → Prop)
    (gathered selected : Nat)
    (moses : head polity)
    (qualification : elders polity)
    (eligibility : chosenFromPeople polity)
    (vote : chosenByPeople polity)
    (twoRoles : ∀ c, chosenFromPeople c → chosenByPeople c → popular c)
    (constitution : ∀ c, head c → elders c → popular c → mixed c)
    (numbersEleven : gathered = 70)
    (answer : selected = 72) :
    (mixed polity ∧ chosenFromPeople polity ∧ chosenByPeople polity) ∧ (selected = gathered + 2 ∧ selected ≠ gathered) := by
  have government := Aquinas.MoralJudicialReasons.the_mosaic_polity_combines_three_features_of_government head elders popular mixed polity moses qualification (twoRoles polity eligibility vote) constitution
  refine ⟨⟨government,eligibility,vote⟩,?_⟩
  rw [answer,numbersEleven]
  decide

end Aquinas.TheChoiceOfOfficersAndTheLimitsOfRoyalPower
