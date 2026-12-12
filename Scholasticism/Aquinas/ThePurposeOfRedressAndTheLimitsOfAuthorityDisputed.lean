import Scholasticism.Aquinas.TheCulpabilityOfAnOmissionAndTheMercyOfTheGiverDisputed
import Scholasticism.Aquinas.RedressAndIntention

namespace Aquinas.ThePurposeOfRedressAndTheLimitsOfAuthorityDisputed

/-- II-II.108.1, arg. 1. The objector appeals to Deuteronomy 32. Applying the condemnation of usurpation to every act classed as redress needs a further premise about the absence of delegated authority. -/
theorem the_objection_from_deuteronomy_requires_every_human_claim_of_judgment_to_usurp_a_divine_prerogative
    {A : Type}
    (claimsJudgment usurps wrongful : A → Prop)
    (allUsurp : ∀ a, claimsJudgment a → usurps a)
    (prohibition : ∀ a, usurps a → wrongful a) :
    ∀ a, claimsJudgment a → wrongful a := fun a h => prohibition a (allUsurp a h)

/-- II-II.108.1, arg. 2. The objection reads the Song of Songs gloss as requiring toleration. Its universal conclusion requires every response to a wrong to be incompatible with the patience the gloss praises. -/
theorem the_appeal_to_patience_excludes_every_response_only_under_an_exhaustive_reading_of_toleration
    {A : Type}
    (response compatibleWithPatience fitting : A → Prop)
    (opposition : ∀ a, response a → ¬ compatibleWithPatience a)
    (norm : ∀ a, fitting a → compatibleWithPatience a) :
    ∀ a, response a → ¬ fitting a := fun a h fit => opposition a h (norm a fit)

/-- II-II.108.1, arg. 3. The objector invokes Augustine on the difference between love and servile fear. Its conclusion needs the additional premise that a community ordered chiefly by love has no other motives in any member. -/
theorem calling_the_new_law_a_law_of_love_excludes_every_role_for_fear_only_on_an_exclusive_reading
    {C : Type}
    (orderedByLove containsServileFear : C → Prop)
    (community : C)
    (augustine : orderedByLove community)
    (exclusive : ∀ c, orderedByLove c → ¬ containsServileFear c) :
    ¬ containsServileFear community := exclusive community augustine

/-- II-II.108.1, arg. 4. The objector takes patience in one’s own injury as controlling the entire question. A rule about a personal grievance concerns a particular reason for action, leaving a separate question concerning the public role. -/
theorem chrysostoms_commendation_of_patience_in_personal_injury_does_not_name_every_ground_of_official_concern
    {D : Type}
    (onlyPersonal publicConcern : D → Prop)
    (personalCase publicCase : D)
    (first : onlyPersonal personalCase)
    (second : publicConcern publicCase)
    (distinction : ∀ d, onlyPersonal d → ¬ publicConcern d) :
    personalCase ≠ publicCase := fun h => distinction publicCase (h ▸ first) second

/-- II-II.108.1, arg. 5. The objection joins Sirach with the gloss on Matthew 13. Its appeal to the parable concerns the protection of those who did not commit a wrong. A general conclusion about every judgment requires extending a condition beyond the case named. -/
theorem the_gloss_on_wheat_and_weeds_is_a_limit_where_innocent_people_would_also_suffer
    {C : Type}
    (endangersInnocent limitedByParable : C → Prop)
    (mixedCase : C)
    (risk : endangersInnocent mixedCase)
    (gloss : ∀ c, endangersInnocent c → limitedByParable c) :
    limitedByParable mixedCase := gloss mixedCase risk

/-- II-II.108.1, s. c.. The contrary invokes the cry for justice in Luke 18. It argues from the permissible object of hope in God to the goodness of the object as understood there. -/
theorem the_appeal_to_luke_eighteen_treats_the_petition_to_god_as_a_judgment_about_its_good_object
    {G : Type}
    (hopedFromGod permissibleObject : G → Prop)
    (justice : G)
    (luke : hopedFromGod justice)
    (premiseOfHope : ∀ g, hopedFromGod g → permissibleObject g) :
    permissibleObject justice := premiseOfHope justice luke

/-- II-II.108.1, ad 1. Aquinas reads Romans 13 as an account of ministry. A claim of divine prerogative without office differs from the circumscribed authority that the passage attributes to an officeholder. -/
theorem an_official_act_within_a_delegated_charge_differs_in_authority_from_an_independent_claim_to_divine_office
    {A : Type}
    (withinCharge usurpation : A → Prop)
    (delegated privateClaim : A)
    (authorized : withinCharge delegated)
    (outside : ¬ withinCharge privateClaim)
    (excess : usurpation privateClaim) :
    (∃ a, withinCharge a) ∧ ∃ a, usurpation a ∧ ¬ withinCharge a := ⟨⟨delegated, authorized⟩, privateClaim, excess, outside⟩

/-- II-II.108.1, ad 2. The reply distinguishes a wrong one personally suffers from injury to neighbors. Personal patience and concern for another can coexist without deriving a license for private retaliation. -/
theorem patience_concerning_a_personal_injury_does_not_erase_responsibility_toward_injured_neighbors
    {P : Type}
    (patientForSelf attendsToNeighbor : P → Prop)
    (person : P)
    (patience : patientForSelf person)
    (neighbor : attendsToNeighbor person) :
    ¬ (∀ p, patientForSelf p → ¬ attendsToNeighbor p) := fun h => h person patience neighbor

/-- II-II.108.1, ad 3. Aquinas distinguishes membership by number from the interior motive he associates with the Gospel. Nominal membership by itself does not guarantee that an act proceeds from love. -/
theorem belonging_to_a_community_and_acting_from_love_are_distinct_predicates_in_the_reply
    {P : Type}
    (member actsFromLove : P → Prop)
    (person : P)
    (counted : member person)
    (motive : ¬ actsFromLove person) :
    ¬ (∀ p, member p → actsFromLove p) := fun h => motive (h person counted)

/-- II-II.108.1, ad 4. The reply distinguishes the person’s own injury from the consequences Aquinas ascribes to an office or community. Following Augustine he also distinguishes readiness of mind to bear an injury from an exhaustive description of outward conduct. -/
theorem a_wrong_bearing_on_an_office_and_a_personal_grievance_are_different_grounds_of_description
    {A : Type}
    (touchesPerson touchesCommunity : A → Prop)
    (incident : A)
    (personal : touchesPerson incident)
    (communal : touchesCommunity incident) :
    ¬ (∀ a, touchesPerson a → ¬ touchesCommunity a) := fun h => h incident personal communal

/-- II-II.108.1, ad 5. Aquinas distinguishes a mixed multitude from one described as acting together. The qualification protecting the innocent blocks the move from some members’ culpability to universal culpability. -/
theorem wrongdoing_by_some_members_of_a_community_does_not_establish_wrongdoing_by_every_member
    {P : Type}
    (inCommunity guilty : P → Prop)
    (innocent offender : P)
    (innocentMember : inCommunity innocent ∧ ¬ guilty innocent)
    (wrongdoer : inCommunity offender ∧ guilty offender) :
    (∃ p, inCommunity p ∧ guilty p) ∧ ¬ (∀ p, inCommunity p → guilty p) := ⟨⟨offender, wrongdoer⟩, fun h => innocentMember.2 (h innocent innocentMember.1)⟩

/-- II-II.108.2, arg. 1. The objector treats recompense for good and a response to wrong as acts of commutative justice. To rule out a distinct allied virtue it must take this public description as exhausting every relevant ground. -/
theorem the_analogy_of_reward_and_redress_depends_on_a_single_description_under_public_exchange
    {A : Type}
    (publicJustice otherGround : A → Prop)
    (response : A)
    (publicRole : publicJustice response)
    (exclusivity : ∀ a, publicJustice a → ¬ otherGround a) :
    ¬ otherGround response := exclusivity response publicRole

/-- II-II.108.2, arg. 2. The objection holds courage and zeal adequate for the act. Their capacity to dispose someone for it does not alone identify the formal ground that would distinguish a virtue. -/
theorem the_dispositions_of_courage_and_zeal_exclude_a_distinct_virtue_only_if_disposition_fixes_the_whole_formal_object
    {A : Type}
    (disposedByCourageOrZeal otherSpecificGround : A → Prop)
    (act : A)
    (disposition : disposedByCourageOrZeal act)
    (ground : otherSpecificGround act) :
    ¬ (∀ a, disposedByCourageOrZeal a → ¬ otherSpecificGround a) := fun h => h act disposition ground

/-- II-II.108.2, arg. 3. The objector infers no special virtue from absence of a corresponding vice. It requires absence of any such opposed fault, which the reply challenges by identifying excess and defect. -/
theorem the_objection_from_no_opposed_vice_requires_the_denial_of_both_excess_and_defect
    {V : Type}
    (specialVirtue hasOpposedVice : V → Prop)
    (redress : V)
    (necessary : ∀ v, specialVirtue v → hasOpposedVice v)
    (allegedAbsence : ¬ hasOpposedVice redress) :
    ¬ specialVirtue redress := fun h => allegedAbsence (necessary redress h)

/-- II-II.108.2, s. c.. The contrary appeals to Cicero’s classification. The result identifies the entry’s place in the division rather than determining the justice of any particular response. -/
theorem ciceros_enumeration_places_redress_among_the_parts_of_justice
    {V : Type}
    (listedByCicero recognizedPart : V → Prop)
    (redress : V)
    (text : listedByCicero redress)
    (reading : ∀ v, listedByCicero v → recognizedPart v) :
    recognizedPart redress := reading redress text

/-- II-II.108.2, ad 1. Aquinas refers back to gratitude. An equal amount can have a contractual or a freely acknowledged title. He uses the distinction of titles to explain how public justice and a particular person’s interest are different formal descriptions. -/
theorem the_distinction_between_a_public_debt_and_a_particular_moral_debt_provides_an_analogy_for_redress
    {T N : Type}
    (amount : T → N)
    (boundByContract : T → Prop)
    (repayment gift : T)
    (equalAmounts : amount repayment = amount gift)
    (legalDebt : boundByContract repayment)
    (spontaneous : ¬ boundByContract gift) :
    ¬ (∀ a b, amount a = amount b → (boundByContract a ↔ boundByContract b)) := Aquinas.ParticularBenefactorsTwoMeasuresOfGiftAndTheRecipientsWillDisputed.equal_returns_can_be_made_under_a_binding_contract_or_spontaneously_as_a_debt_of_gratitude amount boundByContract repayment gift equalAmounts legalDebt spontaneous

/-- II-II.108.2, ad 2. Aquinas assigns courage the removal of fear and charity the root of proper zeal. These two kinds of contribution can be present in a work without exhausting what classifies that work as a distinct moral act. -/
theorem removing_an_impediment_and_supplying_an_acts_remote_motive_do_not_identify_its_specific_object
    {A : Type}
    (unobstructed rootedInCharity hasSpecificObject : A → Prop)
    (act : A)
    (courage : unobstructed act)
    (charity : rootedInCharity act)
    (properGround : hasSpecificObject act) :
    ∃ a, unobstructed a ∧ rootedInCharity a ∧ hasSpecificObject a := ⟨act, courage, charity, properGround⟩

/-- II-II.108.2, ad 3. The reply explains the mean by contrary defects. Exceeding a fitting measure and falling short of it are incompatible failures under one and the same measure. -/
theorem cruelty_and_undue_remissness_are_different_failures_of_the_measure_required_by_justice
    {A : Type}
    (excessive deficient : A → Prop)
    (cruelty negligence : A)
    (first : excessive cruelty ∧ ¬ deficient cruelty)
    (second : deficient negligence ∧ ¬ excessive negligence) :
    cruelty ≠ negligence := fun h => second.2 (h ▸ first.1)

end Aquinas.ThePurposeOfRedressAndTheLimitsOfAuthorityDisputed
