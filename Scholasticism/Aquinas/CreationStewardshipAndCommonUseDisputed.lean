import Scholasticism.Aquinas.LibertyOfMovementAndTheReachOfAnInjuryDisputed
import Scholasticism.Aquinas.JusticeAndPossession

namespace Aquinas.CreationStewardshipAndCommonUseDisputed

/-- II-II.66.1, arg. 1. The objector cites Psalm 23 in the Vulgate, Psalm 24 in Hebrew numbering. Its exclusion concerns attributing to oneself the very dominion proper to God. -/
theorem the_psalm_about_the_lords_earth_excludes_human_claims_to_the_same_independent_dominion
    {G : Type}
    (godsByCreation claimedIndependently justifiedClaim : G → Prop)
    (earth : G)
    (psalm : godsByCreation earth)
    (claim : claimedIndependently earth)
    (exclusiveTitle : ∀ g, godsByCreation g → claimedIndependently g → ¬ justifiedClaim g) :
    ¬ justifiedClaim earth := exclusiveTitle earth psalm claim

/-- II-II.66.1, arg. 2. Basil’s reading of Luke 12 asks the rich man what goods he brought with him. The contradiction concerns a claim of underived possession. -/
theorem the_rich_mans_claim_to_unreceived_goods_is_defeated_by_their_received_origin
    {G : Type}
    (originallyBrought received : G → Prop)
    (harvest : G)
    (gift : received harvest)
    (excludes : ∀ x, received x → ¬ originallyBrought x) :
    ¬ originallyBrought harvest := excludes harvest gift

/-- II-II.66.1, arg. 3. Ambrose connects lordship to power. The objector specifically interprets power as power to change a thing’s nature and so obtains the denial conditionally. -/
theorem the_ambrosian_objection_needs_a_premise_identifying_dominion_with_power_over_nature
    {G : Type}
    (dominion givesNature : G → Prop)
    (creature : G)
    (identification : ∀ g, dominion g → givesNature g)
    (dependence : ¬ givesNature creature) :
    ¬ dominion creature := fun h => dependence (identification creature h)

/-- II-II.66.1, s. c.. Aquinas cites Psalm 8. Reading the language of subjection with reference to use yields an example of a creature available for human use. -/
theorem the_psalmists_subjection_of_creatures_to_humanity_entails_some_human_use_on_the_given_reading
    {G : Type}
    (subjectForUse available : G → Prop)
    (creature : G)
    (psalmEight : subjectForUse creature)
    (interpretation : ∀ g, subjectForUse g → available g) :
    ∃ g, available g := ⟨creature, interpretation creature psalmEight⟩

/-- II-II.66.1, ad 1. The reply affirms divine principal dominion and derives a human power of use from providence’s disposition of goods for bodily sustenance. -/
theorem divine_creation_and_the_providential_order_to_human_sustenance_can_belong_to_one_good
    {G : Type}
    (underDivineDominion forSustenance humanUse : G → Prop)
    (food : G)
    (creation : underDivineDominion food)
    (providence : forSustenance food)
    (useForEnd : ∀ g, forSustenance g → humanUse g) :
    ∃ g, underDivineDominion g ∧ humanUse g := ⟨food, creation, useForEnd food providence⟩

/-- II-II.66.1, ad 2. The reply locates the rich man’s error in regarding goods as principally his, as though he had never received them from God. -/
theorem acknowledging_a_gift_and_claiming_to_be_its_first_source_are_incompatible
    {G : Type}
    (receivedFromGod claimedUnderived : G → Prop)
    (goods : G)
    (gift : receivedFromGod goods)
    (boast : claimedUnderived goods) :
    ¬ (∀ g, claimedUnderived g → ¬ receivedFromGod g) := fun harmonize => harmonize goods boast gift

/-- II-II.66.1, ad 3. The reply accepts exclusive divine power over natures and leaves intact a human power of use. The earlier distinction supplies the counterexample. -/
theorem the_objection_about_natures_leaves_the_distinct_power_of_use_open
    {G : Type}
    (humanUse humanGivesNature : G → Prop)
    (creature : G)
    (rationalUse : humanUse creature)
    (creation : ¬ humanGivesNature creature) :
    ¬ (∀ g, humanUse g → humanGivesNature g) := Aquinas.JusticeAndPossession.power_to_use_a_created_thing_does_not_imply_power_over_its_nature humanUse humanGivesNature creature rationalUse creation

/-- II-II.66.2, arg. 1. The objection concludes that private possession is unlawful when natural law positively prescribes undivided possession and the proposed division contradicts that prescription. -/
theorem the_first_objection_depends_on_reading_natural_community_as_a_positive_ban_on_division
    {G : Type}
    (naturallyRequiresUndivided divides lawfulDivision : G → Prop)
    (thing : G)
    (reading : naturallyRequiresUndivided thing)
    (appropriation : divides thing)
    (opposition : ∀ g, naturallyRequiresUndivided g → divides g → ¬ lawfulDivision g) :
    ¬ lawfulDivision thing := opposition thing reading appropriation

/-- II-II.66.2, arg. 2. Basil compares a first arrival who bars later arrivals with the exclusion of others from goods ordered to common use. -/
theorem basils_theatre_analogy_turns_on_excluding_later_participants_from_a_common_use
    {P G : Type}
    (commonUse : G → Prop)
    (bars defeatsUse : P → G → Prop)
    (firstArrival : P)
    (theatre : G)
    (destination : commonUse theatre)
    (refusal : bars firstArrival theatre)
    (consequence : ∀ p g, commonUse g → bars p g → defeatsUse p g) :
    defeatsUse firstArrival theatre := consequence firstArrival theatre destination refusal

/-- II-II.66.2, arg. 3. Ambrose’s maxim forbids calling common goods exclusively one’s own. The objection still has to determine the respect in which the good is common. -/
theorem ambroses_prohibition_applies_to_a_claim_of_exclusive_use_of_what_is_common
    {G : Type}
    (common exclusiveClaim legitimateClaim : G → Prop)
    (good : G)
    (community : common good)
    (reservation : exclusiveClaim good)
    (ambrose : ∀ g, common g → exclusiveClaim g → ¬ legitimateClaim g) :
    ¬ legitimateClaim good := ambrose good community reservation

/-- II-II.66.2, s. c.. Augustine’s account of the Apostolici supplies the contrary with a property holder whom the Church admits, contrary to the sect’s universal exclusion. -/
theorem augustines_example_of_a_property_holding_church_member_refutes_a_universal_exclusion
    {P : Type}
    (holdsGoods admitted : P → Prop)
    (memberOfChurch : P)
    (privateGoods : holdsGoods memberOfChurch)
    (ecclesialWitness : admitted memberOfChurch) :
    ¬ (∀ p, holdsGoods p → ¬ admitted p) := fun h => h memberOfChurch privateGoods ecclesialWitness

/-- II-II.66.2, ad 1. Aquinas understands natural community as lack of a prior distinction in possession. Model a natural ordering with both allocations admissible and a positive determination selecting one. Every selected allocation then satisfies nature while nature alone leaves an alternative. -/
theorem absence_of_a_natural_allocation_does_not_forbid_a_consistent_positive_allocation
    {S : Type}
    (natural positive : S → Prop)
    (allotted commonHolding : S)
    (agreement : ∀ s, positive s → natural s)
    (determination : positive allotted)
    (openAlternative : natural commonHolding)
    (distinction : ¬ positive commonHolding) :
    natural allotted ∧ ¬ (∀ s, natural s → positive s) := ⟨agreement allotted determination, fun h => distinction (h commonHolding openAlternative)⟩

/-- II-II.66.2, ad 2. A steward prepares access for other participants. -/
theorem a_single_steward_can_open_access_for_every_participant :
    ∃ (administers hasAccess : Bool → Prop),
      (∃ p, administers p ∧ ∀ q, administers q → q = p) ∧
      (∀ p, hasAccess p) ∧ (∃ p, hasAccess p ∧ ¬ administers p) := by
  refine ⟨(fun p => p = true), (fun _ => True), ⟨true, rfl, fun _ h => h⟩, fun _ => True.intro, false, True.intro, ?_⟩
  decide

/-- II-II.66.2, ad 3. The reply restricts Ambrose’s maxim to use and cites the contrast between provision for one’s expenses and the superabundance one reserves. -/
theorem ambroses_warning_about_surplus_concerns_the_goods_available_for_others_use
    {G : Type}
    (surplus commonInUse exclusivelyForOwner : G → Prop)
    (reserve : G)
    (excess : surplus reserve)
    (ambrose : ∀ g, surplus g → commonInUse g)
    (claim : ∀ g, commonInUse g → ¬ exclusivelyForOwner g) :
    ¬ exclusivelyForOwner reserve := claim reserve (ambrose reserve excess)

end Aquinas.CreationStewardshipAndCommonUseDisputed
