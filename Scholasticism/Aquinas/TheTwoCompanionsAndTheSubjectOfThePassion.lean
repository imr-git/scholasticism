import Scholasticism.Aquinas.TheAnointingDivinityAndTheAnointedHumanity
import Scholasticism.Aquinas.TheCalendarsOfPassoverAndThePlaceOfTheOffering

namespace Aquinas.TheTwoCompanionsAndTheSubjectOfThePassion

/-- III.46.11, arg. 1. The first objection reads the contrast of justice and iniquity in 2 Corinthians 6 as excluding the company of the condemned. The deduction requires moving from physical proximity to sharing another’s moral fault. -/
theorem excluding_communion_in_injustice_does_not_exclude_physical_company_without_an_extra_premise
    {P : Type}
    (christ companion : P)
    (just unjust : P → Prop)
    (withOther sharesInFault : P → P → Prop)
    (justice : just christ)
    (fault : unjust companion)
    (incompatibility : ∀ p q, just p → unjust q → ¬ sharesInFault p q)
    (transfer : ∀ p q, withOther p q → sharesInFault p q) :
    ¬ withOther christ companion := fun h => incompatibility _ _ justice fault (transfer _ _ h)

/-- III.46.11, ad 1. Aquinas distinguishes a penalty voluntarily borne from desert of that penalty, then applies the distinction to being counted among wrongdoers. One person who bears this status without deserving it refutes the move from co-location to culpability. -/
theorem voluntarily_accepting_a_place_among_the_condemned_is_compatible_with_innocence
    {P : Type}
    (christ : P)
    (placedAmongCondemned deservesPlacement innocent : P → Prop)
    (position : placedAmongCondemned christ)
    (blameless : innocent christ)
    (justice : ∀ p, innocent p → ¬ deservesPlacement p) :
    (placedAmongCondemned christ ∧ ¬ deservesPlacement christ) ∧ ¬ (∀ p, placedAmongCondemned p → deservesPlacement p) := by
  have free := justice _ blameless
  exact ⟨⟨position,free⟩,fun all => free (all _ position)⟩

/-- III.46.11, arg. 2. Origen on Peter and Ambrose on Luke distinguish imitation or companionship from equality in the Passion. If equal redemptive agency is a condition of pairing in the relevant sense, the absence of a peer precludes pairing under that sense. -/
theorem ambroses_exclusion_of_peers_limits_an_identification_of_the_sufferings_of_others_with_christs_passion
    {P : Type}
    (christ companion : P)
    (peer sharesRedemptiveAgency : P → P → Prop)
    (ambrose : ¬ peer companion christ)
    (equality : ∀ p q, sharesRedemptiveAgency p q → peer p q) :
    ¬ sharesRedemptiveAgency companion christ := fun agency => ambrose (equality _ _ agency)

/-- III.46.11, ad 2. Aquinas reads Origen as excluding suffering for all under the same cause. The companions can occupy the same occasion as Christ while being among those needing another to act for them. Such companionship does not imply joint exercise of that cause. -/
theorem a_companion_who_needs_redemption_can_share_the_occasion_without_sharing_its_unique_redemptive_cause
    {P : Type}
    (companion : P)
    (sameOccasion needsAnother actsAsRedeemer : P → Prop)
    (placement : sameOccasion companion)
    (need : needsAnother companion)
    (distinction : ∀ p, needsAnother p → ¬ actsAsRedeemer p) :
    (sameOccasion companion ∧ ¬ actsAsRedeemer companion) ∧ ¬ (∀ p, sameOccasion p → actsAsRedeemer p) := by
  have different := distinction _ need
  exact ⟨⟨placement,different⟩,fun all => different (all _ placement)⟩

/-- III.46.11, arg. 3. The objection reads Matthew as distributing reproach to both companions and Luke as assigning faith to one. Incompatibility follows only on a common time and a reading that excludes reproach of that person there. A third person is not required by the two texts without these assumptions. -/
theorem a_strict_plural_and_an_unqualified_opposition_between_reproach_and_faith_would_conflict_with_lukes_pair
    {P : Type}
    (believer : P)
    (companion reproaches : P → Prop)
    (luke : companion believer ∧ ¬ reproaches believer)
    (strictPlural : ∀ p, companion p → reproaches p) :
    False := luke.2 (strictPlural _ luke.1)

/-- III.46.11, ad 3. Augustine Harmony III.16 permits a plural used of the group when one member acts. Aquinas also transmits Jerome’s account on which a companion once reproached but later believed. In the temporal reading one person has different responses at different times. This gives no reason to add a third companion. -/
theorem the_same_two_companions_allow_either_a_collective_plural_or_a_change_of_response_over_time
    {P T : Type}
    (one other : P)
    (early late : T)
    (reproaches believes : P → T → Prop)
    (pair : one ≠ other)
    (firstReport : reproaches one early ∧ reproaches other early)
    (laterReport : reproaches one late ∧ believes other late)
    (change : ∀ p t, believes p t → ¬ reproaches p t) :
    one ≠ other ∧ early ≠ late ∧ (∃ p, reproaches p early ∧ ¬ reproaches p late) := by
  have stopped := change other late laterReport.2
  exact ⟨pair,fun eq => stopped (eq ▸ firstReport.2),⟨other,firstReport.2,stopped⟩⟩

/-- III.46.11, s. c.. Isaiah 53:12 is taken as a prophecy of being counted among wrongdoers. The report permits inferring the attribution made to the subject. Identifying this attribution with the subject’s own misconduct would require a further premise. -/
theorem being_numbered_among_offenders_is_a_classification_in_the_saying_of_isaiah
    {P : Type}
    (servant : P)
    (numberedAmongOffenders : P → Prop)
    (ownMisconduct : P → Prop)
    (isaiah : numberedAmongOffenders servant)
    (integrity : ¬ ownMisconduct servant) :
    ¬ (∀ p, numberedAmongOffenders p → ownMisconduct p) := fun all => integrity (all _ isaiah)

/-- III.46.11, co.. Bede’s interpretation in the fourth consideration compares two persons with similar visible austerity. The end sought can be eternal glory or human praise. A shared outward act therefore fails to decide which end is sought. This is one of four divine readings distinguished from the hostile actors’ intent. -/
theorem a_shared_outward_discipline_does_not_by_itself_identify_its_practitioners_ends
    {P E : Type}
    (first second : P)
    (practice : E)
    (performs : P → E → Prop)
    (seeksDivineGlory : P → Prop)
    (outward : performs first practice ∧ performs second practice)
    (firstEnd : seeksDivineGlory first)
    (secondEnd : ¬ seeksDivineGlory second) :
    (∃ e, performs first e ∧ performs second e) ∧ ¬ (∀ a b e, performs a e → performs b e → (seeksDivineGlory a ↔ seeksDivineGlory b)) := ⟨⟨practice,outward⟩,fun all => secondEnd ((all _ _ _ outward.1 outward.2).mp firstEnd)⟩

/-- III.46.12, arg. 1. The objector interprets Paul’s Lord of glory in 1 Corinthians 2:8. Identifying the Lord of glory as the suffered-against subject supplies a true personal predication. To locate the suffering in divinity one would need to identify the grounds of the title and the suffering as well. -/
theorem a_title_derived_from_divinity_identifies_the_bearer_harmed_without_yet_identifying_the_nature_in_which_harm_occurs
    {P : Type}
    (christ lordOfGlory : P)
    (suffers : P → Prop)
    (paul : suffers lordOfGlory)
    (subject : lordOfGlory = christ) :
    suffers christ := subject ▸ paul

/-- III.46.12, ad 1. The reply separates who is called Lord of glory from the nature according to which he suffers. III.16.5 supplies a real ground of the personal predication and excludes passibility of deity. Identifying the personal subject under his title preserves both judgments. -/
theorem the_lord_of_glory_has_a_ground_for_suffering_in_his_humanity_while_deity_remains_impassible
    {P N : Type}
    (lord christ : P)
    (human divine : N)
    (passible : N → Prop)
    (ground : P → N → Prop)
    (identity : lord = christ)
    (passion : ground christ human)
    (proper : ∀ n, passible n → n = human)
    (distinct : divine ≠ human) :
    (∃ n, ground lord n) ∧ ¬ passible divine := by
  have respects := Aquinas.TheAnointingDivinityAndTheAnointedHumanity.the_person_who_suffers_has_a_ground_for_passion_without_making_deity_passible christ human divine passible ground passion proper distinct
  exact ⟨identity.symm ▸ respects.1,respects.2.1⟩

/-- III.46.12, arg. 2. The objection starts from God as the source of salvation. If a fruitful event required involvement of a divine agent, and every such involvement required deity itself to suffer, fruitful suffering would entail a divine natural change. The second step is disputed. -/
theorem the_objection_from_salvific_efficacy_needs_to_identify_divine_causality_with_a_divine_nature_undergoing_change
    {E : Type}
    (passion : E)
    (saves divineAgency deitySuffers : E → Prop)
    (fruit : saves passion)
    (source : ∀ e, saves e → divineAgency e)
    (inference : ∀ e, divineAgency e → deitySuffers e) :
    deitySuffers passion := inference _ (source _ fruit)

/-- III.46.12, ad 2. The sermon in the Ephesian dossier traces the fruit of death to the identity of the one who dies. Its accompanying insistence on divine impassibility prevents identifying efficacy of the personal act with an alteration in deity. This gives a counterexample to the premise of the second objection. -/
theorem the_salvific_suffering_of_a_divine_person_does_not_require_change_in_the_divine_nature
    {E : Type}
    (passion : E)
    (deathOfDivinePerson saves altersDeity : E → Prop)
    (personal : deathOfDivinePerson passion)
    (efficacy : ∀ e, deathOfDivinePerson e → saves e)
    (impassible : ¬ altersDeity passion) :
    (saves passion ∧ ¬ altersDeity passion) ∧ ¬ (∀ e, saves e → altersDeity e) := by
  have fruit := efficacy _ personal
  exact ⟨⟨fruit,impassible⟩,fun all => impassible (all _ fruit)⟩

/-- III.46.12, arg. 3. The objection takes a purported punishment as evidence of an offense against God and moves from that description to the nature in which Christ suffered. The conditional records the disputed move as a rule about an act. No historical or collective culpability is assumed. -/
theorem an_inference_from_the_gravity_of_an_offense_to_injury_of_the_divine_nature_requires_an_extra_rule
    {A : Type}
    (act : A)
    (gravityOfferedAsSign directedAgainstDivinePerson harmsDivineNature : A → Prop)
    (sign : ∀ a, gravityOfferedAsSign a → directedAgainstDivinePerson a)
    (transfer : ∀ a, directedAgainstDivinePerson a → harmsDivineNature a) :
    gravityOfferedAsSign act → harmsDivineNature act := fun indication => transfer _ (sign _ indication)

/-- III.46.12, ad 3. The Ephesian sermon uses the illustration of a written imperial command. Damage to its material bearer can signify an affront to the speaker while the word is unaffected in its own nature. Aquinas applies this distinction to personal attribution. The formal comparison concerns the sign, the offense and its object. -/
theorem the_offense_against_an_imperial_word_need_not_consist_in_a_physical_injury_to_the_word_itself
    {E : Type}
    (act : E)
    (damagesDocument aimsToReject repudiatesCommand injuresWordPhysically : E → Prop)
    (material : damagesDocument act)
    (intention : aimsToReject act)
    (meaning : ∀ e, damagesDocument e → aimsToReject e → repudiatesCommand e)
    (word : ¬ injuresWordPhysically act) :
    (repudiatesCommand act ∧ ¬ injuresWordPhysically act) ∧ ¬ (∀ e, repudiatesCommand e → injuresWordPhysically e) := by
  have rejection := meaning _ material intention
  exact ⟨⟨rejection,word⟩,fun all => word (all _ rejection)⟩

/-- III.46.12, s. c.. Athanasius to Epictetus grounds impassibility in the Word’s divine nature. By the sense of impassibility the natural predication is excluded. Cyril’s further assertion in the answer concerns the person suffering in flesh. -/
theorem the_words_impassible_by_nature_exclude_divine_natural_suffering_while_leaving_the_personal_subject_to_be_specified
    {P N : Type}
    (word : P)
    (divine : N)
    (impassible : N → Prop)
    (suffersIn : P → N → Prop)
    (athanasius : impassible divine)
    (meaning : ∀ p n, impassible n → ¬ suffersIn p n) :
    ¬ suffersIn word divine := meaning _ _ athanasius

end Aquinas.TheTwoCompanionsAndTheSubjectOfThePassion
