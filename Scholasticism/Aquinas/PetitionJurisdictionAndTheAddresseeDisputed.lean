import Scholasticism.Aquinas.ChangeOfMatterAndTheLimitsOfConfirmationDisputed
import Scholasticism.Aquinas.AdjurationAndAuthority

namespace Aquinas.PetitionJurisdictionAndTheAddresseeDisputed

/-- II-II.90.1, arg. 1. The objection takes Origen’s reading to prohibit swearing and argues that an adjuration cannot be licit if the corresponding oath would be illicit. The scope of the latter analogy is at issue. -/
theorem origens_objection_transfers_a_reading_of_the_gospel_about_oaths_to_adjuration
    {A : Type}
    (permissibleOath permissibleAdjuration : A → Prop)
    (highPriestsDemand : A)
    (prohibition : ¬ permissibleOath highPriestsDemand)
    (analogy : ∀ a, permissibleAdjuration a → permissibleOath a) :
    ¬ permissibleAdjuration highPriestsDemand := fun h => prohibition (analogy highPriestsDemand h)

/-- II-II.90.1, arg. 2. The objection condemns wrongful compulsion. To extend the condemnation to every adjuration it must subsume every such address under the coercive form. -/
theorem the_objection_from_compulsion_requires_treating_every_adjuration_as_an_imposition_on_an_unwilling_person
    {A : Type}
    (adjuration compelsWithoutTitle lawful : A → Prop)
    (identification : ∀ a, adjuration a → compelsWithoutTitle a)
    (norm : ∀ a, compelsWithoutTitle a → ¬ lawful a) :
    ¬ (∃ a, adjuration a ∧ lawful a) := fun ⟨a, address, permitted⟩ => norm a (identification a address) permitted

/-- II-II.90.1, arg. 3. The objection assumes that to adjure another person means to require that person to swear. On this assumption the superior’s jurisdiction is needed even where the speech is a request. -/
theorem equating_adjuration_with_imposition_of_an_oath_transfers_the_jurisdictional_requirement_to_every_speaker
    {P : Type}
    (mayAdjure mayRequireOath holdsJurisdiction : P → Prop)
    (petitioner : P)
    (noOffice : ¬ holdsJurisdiction petitioner)
    (identification : ∀ p, mayAdjure p → mayRequireOath p)
    (authority : ∀ p, mayRequireOath p → holdsJurisdiction p) :
    ¬ mayAdjure petitioner := fun h => noOffice (authority petitioner (identification petitioner h))

/-- II-II.90.1, s. c.. Aquinas adduces Romans 12, alongside prayer to God. An apostolic appeal is an instance of an appeal by a sacred thing even when the addressee incurs no oath. -/
theorem pauls_appeal_by_the_mercies_of_god_supplies_a_petition_invoking_something_sacred
    {A : Type}
    (invokesSacred permitted imposesOath : A → Prop)
    (paulsAppeal : A)
    (romans : invokesSacred paulsAppeal)
    (exampleOfPetition : permitted paulsAppeal)
    (petition : ¬ imposesOath paulsAppeal) :
    ∃ a, invokesSacred a ∧ permitted a ∧ ¬ imposesOath a := ⟨paulsAppeal, romans, exampleOfPetition, petition⟩

/-- II-II.90.1, ad 1. Aquinas restricts Origen’s criticism to an attempted imposition. The result on jurisdiction applies to the high priest’s demand of Christ under the assumptions of this reading. -/
theorem origens_example_of_the_high_priest_is_read_as_an_attempt_to_impose_necessity_without_jurisdiction
    {P : Type}
    (subjectToSpeaker liableToCommand mayCompelByAdjuration : P → Prop)
    (addressee : P)
    (independence : ¬ subjectToSpeaker addressee)
    (jurisdiction : ∀ p, liableToCommand p → subjectToSpeaker p)
    (authority : ∀ p, mayCompelByAdjuration p → liableToCommand p) :
    ¬ mayCompelByAdjuration addressee := Aquinas.AdjurationAndAuthority.sacred_invocation_does_not_create_jurisdiction_over_another subjectToSpeaker liableToCommand mayCompelByAdjuration addressee independence jurisdiction authority

/-- II-II.90.1, ad 2. The reply restricts the second objection to the imposition of necessity. In a noncoercive petition the addressee remains free to decline. -/
theorem an_argument_excluding_coercion_does_not_cover_a_petition_that_leaves_the_other_person_free
    {A : Type}
    (petitions leavesFree imposesNecessity : A → Prop)
    (appeal : A)
    (request : petitions appeal)
    (liberty : leavesFree appeal)
    (incompatible : ∀ a, leavesFree a → ¬ imposesNecessity a) :
    ∃ a, petitions a ∧ ¬ imposesNecessity a := ⟨appeal, request, incompatible appeal liberty⟩

/-- II-II.90.1, ad 3. The reply distinguishes moving a human will from requesting what God eternally wills to give. On these theological premises the recipient can receive a good without God undergoing a change of will. -/
theorem a_petition_can_refer_to_eternal_divine_goodness_without_postulating_a_change_of_divine_will
    {G : Type}
    (eternallyWilled bestowedInAnswer requiresChangeInWill : G → Prop)
    (gift : G)
    (eternity : eternallyWilled gift)
    (answer : bestowedInAnswer gift)
    (immutability : ∀ g, eternallyWilled g → ¬ requiresChangeInWill g) :
    ∃ g, bestowedInAnswer g ∧ ¬ requiresChangeInWill g := ⟨gift, answer, immutability gift eternity⟩

/-- II-II.90.2, arg. 1. The objection attributes a delimitation of authority to Origen. Its conclusion about a kind of appeal requires the premise that this kind falls outside the grant. The historical polemical comparison supplies no additional logical premise here. -/
theorem the_objection_from_origen_turns_on_the_scope_of_the_authority_it_claims_christ_gave
    {A : Type}
    (authorizedByChrist permissibleInHisName : A → Prop)
    (proposedAppeal : A)
    (origenReading : ¬ authorizedByChrist proposedAppeal)
    (grant : ∀ a, permissibleInHisName a → authorizedByChrist a) :
    ¬ permissibleInHisName proposedAppeal := fun h => origenReading (grant proposedAppeal h)

/-- II-II.90.2, arg. 2. The objection cites a forbidden appeal for assistance. It disproves permission for every invocation of that kind, while leaving the scope of the forbidden feature to be determined. -/
theorem an_illicit_instance_of_an_invocation_excludes_blanket_permission_for_its_entire_kind
    {A : Type}
    (invocation permitted : A → Prop)
    (illicitAppeal : A)
    (practiced : invocation illicitAppeal)
    (forbidden : ¬ permitted illicitAppeal) :
    ¬ (∀ a, invocation a → permitted a) := fun h => forbidden (h illicitAppeal practiced)

/-- II-II.90.2, arg. 3. The objector invokes the prohibition of fellowship with spiritual adversaries in 1 Corinthians 10. Its universal conclusion depends on construing every form of address as entering into fellowship. -/
theorem the_objection_from_first_corinthians_requires_every_address_to_establish_fellowship
    {A : Type}
    (addressed establishesFellowship permitted : A → Prop)
    (bridge : ∀ a, addressed a → establishesFellowship a)
    (paulineNorm : ∀ a, establishesFellowship a → ¬ permitted a) :
    ∀ a, addressed a → ¬ permitted a := fun a h => paulineNorm a (bridge a h)

/-- II-II.90.2, s. c.. Aquinas takes the ending of Mark as attributing a particular authority in Christ’s name. On that exegesis one instance of authorized resistance excludes a blanket prohibition. -/
theorem the_markan_text_supplies_a_limited_authorized_case_in_the_contrary_argument
    {A : Type}
    (inDivineName fallsUnderGrant prohibited : A → Prop)
    (resistance : A)
    (mark : inDivineName resistance)
    (authorization : fallsUnderGrant resistance)
    (interpretation : ∀ a, fallsUnderGrant a → ¬ prohibited a) :
    ¬ (∀ a, inDivineName a → prohibited a) := fun h => interpretation resistance authorization (h resistance mark)

/-- II-II.90.2, ad 1. Aquinas reads Origen’s prohibition as concerning a benevolent solicitation. Under this interpretation it leaves open the separate question about resisting harm. -/
theorem the_reply_reads_origens_prohibition_as_directed_to_soliciting_goodwill
    {A : Type}
    (seeksGoodwill coveredByOrigen : A → Prop)
    (ordinaryResistance : A)
    (differentEnd : ¬ seeksGoodwill ordinaryResistance)
    (reading : ∀ a, coveredByOrigen a → seeksGoodwill a) :
    ¬ coveredByOrigen ordinaryResistance := fun h => differentEnd (reading ordinaryResistance h)

/-- II-II.90.2, ad 2. The reply cites Chrysostom on Mark 1. Even a true statement does not by itself make the speaker a source to whom assent is owed. -/
theorem a_truthful_utterance_is_insufficient_to_establish_the_authority_of_its_source
    {P S : Type}
    (utters : P → S → Prop)
    (trueClaim : S → Prop)
    (mayTrustAsAuthority : P → Prop)
    (adversary : P)
    (saying : S)
    (reported : utters adversary saying)
    (trueInThisCase : trueClaim saying)
    (restriction : ¬ mayTrustAsAuthority adversary) :
    ¬ (∀ p s, utters p s → trueClaim s → mayTrustAsAuthority p) := fun h => restriction (h adversary saying reported trueInThisCase)

/-- II-II.90.2, ad 3. Aquinas distinguishes ends. On his ordinary-case premises the distinction already proved yields different moral judgments for rejecting harmful association and seeking it. -/
theorem rejecting_an_alliance_and_asking_for_one_have_opposite_relations_to_fellowship
    {A : Type}
    (repelsHarm seeksAlliance allowedInOrdinaryCase : A → Prop)
    (resistance appeal : A)
    (resists : repelsHarm resistance)
    (authorized : ∀ a, repelsHarm a → allowedInOrdinaryCase a)
    (alliance : seeksAlliance appeal)
    (excluded : ∀ a, seeksAlliance a → ¬ allowedInOrdinaryCase a) :
    allowedInOrdinaryCase resistance ∧ ¬ allowedInOrdinaryCase appeal := Aquinas.AdjurationAndAuthority.resisting_an_adversary_and_asking_him_for_assistance_have_different_ends repelsHarm seeksAlliance allowedInOrdinaryCase resistance appeal resists authorized alliance excluded

/-- II-II.90.3, arg. 1. The objection treats the creature itself as the sole intended addressee. On that reading its inability to understand excludes successful address in the relevant sense. -/
theorem a_direct_speech_act_addressed_only_to_a_nonunderstanding_thing_fails_the_condition_for_communication
    {P : Type}
    (canUnderstand receivesIntelligibleAddress : P → Prop)
    (creature : P)
    (nonrational : ¬ canUnderstand creature)
    (speech : ∀ p, receivesIntelligibleAddress p → canUnderstand p) :
    ¬ receivesIntelligibleAddress creature := fun h => nonrational (speech creature h)

/-- II-II.90.3, arg. 2. The objector assimilates eligibility as the addressee of adjuration to capacity for an oath. The conclusion is conditional on that identification. -/
theorem the_analogy_with_swearing_excludes_address_to_a_creature_only_if_the_addressee_must_be_able_to_swear
    {P : Type}
    (mayBeAddressed capableOfOath : P → Prop)
    (creature : P)
    (incapacity : ¬ capableOfOath creature)
    (analogy : ∀ p, mayBeAddressed p → capableOfOath p) :
    ¬ mayBeAddressed creature := fun h => incapacity (analogy creature h)

/-- II-II.90.3, arg. 3. The objection reserves direct petition for a free agent and an effective command for a speaker with authority. Its argument excludes direct address under either description in the case stipulated. -/
theorem the_objection_exhausts_two_modes_of_direct_address_by_excluding_each_in_its_own_way
    {P : Type}
    (controlsOwnAct subjectToSpeaker canPetitionDirectly canCommandDirectly : P → Prop)
    (creature : P)
    (noFreedom : ¬ controlsOwnAct creature)
    (noAuthority : ¬ subjectToSpeaker creature)
    (petition : ∀ p, canPetitionDirectly p → controlsOwnAct p)
    (command : ∀ p, canCommandDirectly p → subjectToSpeaker p) :
    ¬ (canPetitionDirectly creature ∨ canCommandDirectly creature) := fun h => h.elim (fun t => noFreedom (petition creature t)) (fun t => noAuthority (command creature t))

/-- II-II.90.3, s. c.. The contrary reports a narrative about Simon and Jude. If this is a permissible example of addressing creatures in the grammatical sense, such wording cannot be universally excluded. The operative addressee remains a separate question. -/
theorem the_hagiographical_counterexample_concerns_the_visible_thing_named_in_the_address
    {A : Type}
    (namesCreature acceptedExample : A → Prop)
    (narrative : A)
    (language : namesCreature narrative)
    (received : acceptedExample narrative) :
    ¬ (∀ a, namesCreature a → ¬ acceptedExample a) := fun h => h narrative language received

end Aquinas.PetitionJurisdictionAndTheAddresseeDisputed
