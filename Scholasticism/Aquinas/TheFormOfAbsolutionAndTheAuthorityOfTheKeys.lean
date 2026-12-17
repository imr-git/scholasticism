import Scholasticism.Lombard.SeparatedSpousesStatusAndVowsArguments
import Scholasticism.Lombard.SatisfactionAndConfessionArguments
import Scholasticism.Aquinas.TheActsOfPenanceTheirSignsAndTheirObject

namespace Aquinas.TheFormOfAbsolutionAndTheAuthorityOfTheKeys

/-- III.84.3, arg. 1. The prayers at Prime, Compline and on Holy Thursday ask for pardon. The objection needs an identity of scope between these offices and the absolution under discussion before they can serve as counterexamples. -/
theorem the_public_prayers_would_disprove_the_necessity_of_an_indicative_word_if_all_public_absolutions_were_sacramental
    {C : Type}
    (compline : C)
    (publicOffice indicative sacramental : C → Prop)
    (office : publicOffice compline)
    (petition : ¬ indicative compline)
    (allPublic : ∀ c, publicOffice c → sacramental c) :
    ¬ (∀ c, sacramental c → indicative c) := fun h => petition (h _ (allPublic _ office))

/-- III.84.3, ad 1. The public supplication seeks remission. A related petition can precede sacramental absolution to remove an impediment in the penitent. Requesting an effect and signifying that it is now being conferred impose different requirements on the words. -/
theorem a_prayer_for_forgiveness_and_a_form_signifying_present_release_can_belong_to_the_same_rite_in_different_roles
    {W : Type}
    (petition release : W)
    (asks signifiesPresent prepares suitedAsForm : W → Prop)
    (prayer : asks petition ∧ ¬ signifiesPresent petition)
    (preparation : ∀ w, asks w → prepares w)
    (releaseWord : signifiesPresent release)
    (formRule : ∀ w, suitedAsForm w ↔ signifiesPresent w) :
    (prepares petition ∧ ¬ suitedAsForm petition) ∧ suitedAsForm release := ⟨⟨preparation _ prayer.1,fun h => prayer.2 ((formRule _).1 h)⟩,(formRule _).2 releaseWord⟩

/-- III.84.3, arg. 2. Leo’s sentence makes supplication necessary for obtaining indulgence in the ministry being discussed. Locating the prayer in the form requires a further premise about the role of that necessary element. -/
theorem the_necessity_of_priestly_supplication_would_make_the_form_itself_a_prayer_only_if_every_necessary_supplication_were_the_form
    {R : Type}
    (rite : R)
    (pardonObtained includesPrayer formIsPrayer : R → Prop)
    (occasion : pardonObtained rite)
    (leo : ∀ r, pardonObtained r → includesPrayer r)
    (placement : ∀ r, includesPrayer r → formIsPrayer r) :
    formIsPrayer rite := placement _ (leo _ occasion)

/-- III.84.3, ad 2. Leo supplies an entrusted office of prescribing satisfaction and readmitting the penitent. Lombard quotes both clauses. Aquinas locates the quoted supplication before absolution. Its necessity therefore allows a subsequent ministerial act. -/
theorem leos_ministerial_order_and_a_prayer_before_absolution_allow_for_an_act_of_reconciliation_beyond_the_supplication
    {S : Type}
    (prescription returnToCommunion prayer : S)
    (purified assignsSatisfaction readmits prays : S → Prop)
    (prescribed : assignsSatisfaction prescription)
    (unfinished : ¬ purified prescription)
    (cleansed : purified returnToCommunion)
    (office : ∀ t, purified t → readmits t)
    (ordered : ∀ t, readmits t → purified t)
    (preceding : prays prayer ∧ ¬ readmits prayer) :
    (assignsSatisfaction prescription ∧ ¬ readmits prescription) ∧ (readmits returnToCommunion ∧ ¬ (∀ t, prays t → readmits t)) := by
  have order := Lombard.leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy prescription returnToCommunion purified assignsSatisfaction readmits prescribed unfinished cleansed office ordered
  exact ⟨order.1,order.2,fun h => preceding.2 (h _ preceding.1)⟩

/-- III.84.3, arg. 3. The objector identifies absolution and forgiveness and takes divine exclusivity without qualifying the manner of acting. The reply distinguishes the source of inward efficacy from its instrument. -/
theorem identifying_every_absolution_with_inward_cleansing_by_ones_own_authority_would_reserve_the_act_to_god
    {A : Type}
    (minister god : A)
    (absolves cleansesOnOwnAuthority : A → Prop)
    (office : minister ≠ god)
    (identityClaim : ∀ a, absolves a → cleansesOnOwnAuthority a)
    (source : ∀ a, cleansesOnOwnAuthority a → a = god) :
    ¬ absolves minister := fun h => office (source _ (identityClaim _ h))

/-- III.84.3, ad 3. Matthew 16 grants the keys and John 20 speaks of forgiving. The minister can perform both through the words entrusted to him even when the originating power belongs to God alone. -/
theorem the_authority_of_the_giver_and_the_ministry_of_the_speaker_allow_both_release_and_forgiveness_to_be_attributed_to_the_priest_in_a_qualified_sense
    {A : Type}
    (god minister : A)
    (bearsKeys commissionedInJohn ministeriallyReleases ministeriallyForgives sourceOfPower : A → Prop)
    (distinct : minister ≠ god)
    (keys : bearsKeys minister)
    (johannine : commissionedInJohn minister)
    (matthew : ∀ a, bearsKeys a → ministeriallyReleases a)
    (john : ∀ a, commissionedInJohn a → ministeriallyForgives a)
    (reserved : ∀ a, sourceOfPower a → a = god) :
    (ministeriallyReleases minister ∧ ministeriallyForgives minister) ∧ ¬ sourceOfPower minister := ⟨⟨matthew _ keys,john _ johannine⟩,fun h => distinct (reserved _ h)⟩

/-- III.84.3, arg. 4. The objection compares the grants to heal and to absolve. It carries a description of what the apostles said in healing over to the different commission of the keys. -/
theorem transferring_the_prayer_form_of_an_apostolic_healing_to_every_commission_would_exclude_a_first_person_sacramental_form
    {C : Type}
    (healing penance : C)
    (apostolic firstPerson prayerOnly : C → Prop)
    (healingCase : apostolic healing ∧ prayerOnly healing)
    (keys : apostolic penance)
    (parallel : ∀ a b, apostolic a → apostolic b → prayerOnly a → prayerOnly b)
    (words : ∀ a, prayerOnly a → ¬ firstPerson a) :
    ¬ firstPerson penance := words _ (parallel _ _ healingCase.1 keys healingCase.2)

/-- III.84.3, ad 4. The reply first distinguishes healing granted upon a prayer from instrumental sacramental agency. Even in a healing Peter gives what he has and commands the lame man to rise in the name of Jesus. The example qualifies the premise about all apostolic utterances. -/
theorem peters_command_in_acts_three_refutes_a_universal_requirement_of_deprecatory_language_in_apostolic_healings
    {E : Type}
    (episode : E)
    (healing spokenInChristsName command prayerOnly : E → Prop)
    (narrative : healing episode ∧ spokenInChristsName episode)
    (imperative : command episode)
    (difference : ∀ e, command e → ¬ prayerOnly e) :
    (spokenInChristsName episode ∧ ¬ prayerOnly episode) ∧ ¬ (∀ e, healing e → prayerOnly e) := by
  have no := difference _ imperative
  exact ⟨⟨narrative.2,no⟩,fun h => no (h _ narrative.1)⟩

/-- III.84.3, arg. 5. The objection understands absolution as a report of a prior fact. Appealing to the revelation preceding Peter’s commission, it asks how such knowledge could be claimed by an ordinary priest. -/
theorem a_merely_declarative_reading_would_require_private_revelation_if_every_truthful_declaration_reported_a_privately_known_pardon
    {A : Type}
    (priest : A)
    (justifiedReport knowsPardon specialRevelation : A → Prop)
    (report : ∀ a, justifiedReport a → knowsPardon a)
    (accessRule : ∀ a, knowsPardon a → specialRevelation a)
    (ordinary : ¬ specialRevelation priest) :
    ¬ justifiedReport priest := fun h => ordinary (accessRule _ (report _ h))

/-- III.84.3, ad 5. Augustine on the reconciliation of spouses gives a case in which the keys permit confidence in pardon after repentance. Aquinas grounds the minister’s act in general revelation and distinguishes its efficacy from an obstacle in the recipient. -/
theorem the_certainty_of_the_instituted_sign_allows_the_minister_to_act_without_private_revelation_while_the_recipient_can_obstruct_its_fruit
    {C : Type}
    (restored blocked : C)
    (repents persists condones mayReconcile commissioned specialRevelation fruitful : C → Prop)
    (change : repents restored)
    (desists : ∀ c, repents c → ¬ persists c)
    (complicity : ∀ c, condones c → persists c)
    (pardon : ∀ c, repents c → mayReconcile c)
    (commission : commissioned restored ∧ commissioned blocked)
    (noPrivate : ¬ specialRevelation restored)
    (obstacle : ¬ fruitful blocked) :
    (mayReconcile restored ∧ ¬ condones restored) ∧ ¬ (∀ c, commissioned c → specialRevelation c) ∧ ¬ (∀ c, commissioned c → fruitful c) := ⟨Lombard.a_prohibition_on_condoning_continued_adultery_does_not_exclude_reconciliation_after_repentance restored repents persists condones mayReconcile change desists complicity pardon,fun h => noPrivate (h _ commission.1),fun h => obstacle (h _ commission.2)⟩

/-- III.84.3, s. c.. The counterauthority compares Christ’s final commission in Matthew 28 with the grant to Peter in Matthew 16. The inference depends on the comparable authorization to name the entrusted act in the first person. -/
theorem the_authorization_to_speak_in_the_first_person_in_baptism_can_be_extended_by_the_corresponding_commission_to_loose
    {R : Type}
    (baptism penance : R)
    (entrusted firstPersonForm : R → Prop)
    (baptismalCommission : entrusted baptism ∧ firstPersonForm baptism)
    (keys : entrusted penance)
    (correspondence : ∀ r, entrusted baptism → firstPersonForm baptism → entrusted r → firstPersonForm r) :
    firstPersonForm penance := correspondence _ baptismalCommission.1 baptismalCommission.2 keys

/-- III.84.3, co.. Proverbs 5 figures faults as bonds. The proximate acts of the penitent presuppose the fault to be undone. The priest’s completion signifies judicial release. The Eucharistic formula supplies the comparison with consecration of an exterior thing. -/
theorem words_of_release_are_suited_to_the_removal_of_a_bond_while_the_words_for_use_or_consecration_of_matter_answer_different_acts
    {W F : Type}
    (absolution : W)
    (release : F)
    (signifies : W → F → Prop)
    (effected : F → Prop)
    (suited : W → Prop)
    (consecratesMaterial : W → Prop)
    (meaning : signifies absolution release)
    (effectOfRite : effected release)
    (agreement : ∀ w f, signifies w f → effected f → suited w)
    (removal : ¬ consecratesMaterial absolution) :
    suited absolution ∧ ¬ (∀ w, suited w → consecratesMaterial w) := by
  have fit := Aquinas.Tertia.words_signifying_judicial_release_fit_a_sacrament_ordered_to_remission W F absolution release signifies effected suited meaning effectOfRite agreement
  exact ⟨fit,fun h => removal (h _ fit)⟩

end Aquinas.TheFormOfAbsolutionAndTheAuthorityOfTheKeys
