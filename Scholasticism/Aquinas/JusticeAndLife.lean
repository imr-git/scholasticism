import Scholasticism.Aquinas.JusticeAndPartiality

namespace Aquinas.JusticeAndLife

/-- II-II.64.1, co.. Aquinas combines the scriptural grant of plants for food with a further grant concerning animals in his account of the use of living things. -/
theorem the_genesis_food_grants_include_two_different_scriptural_examples
    {K : Type}
    (grantedForFood : K → Prop)
    (plants animals : K)
    (genesisOne : grantedForFood plants)
    (genesisNine : grantedForFood animals)
    (distinction : plants ≠ animals) :
    ∃ x y, grantedForFood x ∧ grantedForFood y ∧ x ≠ y := ⟨plants, animals, genesisOne, genesisNine, distinction⟩

/-- II-II.64.2, co.. The proposed analogy in Aquinas’s historical penal argument depends on preservation of the whole. Mere membership does not satisfy that premise. -/
theorem a_part_whole_analogy_needs_a_further_premise_about_the_good_of_the_community
    {C : Type}
    (concernsMember harmsCommonGood preservesCommonGood fitsAnalogy : C → Prop)
    (countercase : C)
    (membership : concernsMember countercase)
    (loss : harmsCommonGood countercase)
    (opposition : ∀ c, harmsCommonGood c → ¬ preservesCommonGood c)
    (commonEnd : ∀ c, fitsAnalogy c → preservesCommonGood c) :
    concernsMember countercase ∧ ¬ fitsAnalogy countercase := ⟨membership, fun h => opposition countercase loss (commonEnd countercase h)⟩

/-- II-II.64.3, co.. Aquinas’s separation of public office and private initiative imposes a limit on claims to act for the community. -/
theorem care_for_a_community_does_not_belong_to_every_private_person_as_an_office
    {P : Type}
    (holdsPublicTrust entitledByOffice : P → Prop)
    (privatePerson : P)
    (privateStanding : ¬ holdsPublicTrust privatePerson)
    (commission : ∀ p, entitledByOffice p → holdsPublicTrust p) :
    ¬ entitledByOffice privatePerson := fun h => privateStanding (commission privatePerson h)

/-- II-II.64.4, co.. Aquinas reads First Peter’s witness to Christ’s nonretaliation as specifying the exemplary act represented in the office of the altar. -/
theorem imitation_of_christs_nonretaliation_shapes_the_ministry_of_the_altar
    {P : Type}
    (ministersAtAltar representsPassion calledToNonretaliation : P → Prop)
    (minister : P)
    (office : ministersAtAltar minister)
    (sacrament : ∀ p, ministersAtAltar p → representsPassion p)
    (imitation : ∀ p, representsPassion p → calledToNonretaliation p) :
    calledToNonretaliation minister := imitation minister (sacrament minister office)

/-- II-II.64.5, co.. One of Aquinas’s three arguments against suicide concerns the shared good of the community to which a person belongs. -/
theorem the_preservation_of_one_members_life_is_also_a_good_of_the_community
    {P C : Type}
    (memberOf lifeContributesTo : P → C → Prop)
    (person : P)
    (community : C)
    (membership : memberOf person community)
    (commonGood : ∀ p c, memberOf p c → lifeContributesTo p c) :
    ∃ c, memberOf person c ∧ lifeContributesTo person c := ⟨community, membership, commonGood person community membership⟩

/-- II-II.64.6, co.. Aquinas’s protection of innocent life rules out a justification which would require treating the innocent person as guilty. -/
theorem innocence_excludes_the_claim_of_personal_culpability
    {P : Type}
    (innocent guilty treatedAsCulpableWithJustice : P → Prop)
    (person : P)
    (innocence : innocent person)
    (exclusion : ∀ p, innocent p → ¬ guilty p)
    (fairness : ∀ p, treatedAsCulpableWithJustice p → guilty p) :
    ¬ treatedAsCulpableWithJustice person := fun h => exclusion person innocence (fairness person h)

/-- II-II.64.7, co.. The distinction between an intended effect and another effect beside the intention establishes why their common origin alone does not identify the object of choice. -/
theorem two_effects_of_one_act_need_not_share_the_same_intention
    {A E : Type}
    (causes intends : A → E → Prop)
    (act : A)
    (intended incidental : E)
    (one : causes act intended)
    (other : causes act incidental)
    (purpose : intends act intended)
    (besideIntention : ¬ intends act incidental) :
    (∃ e, causes act e ∧ intends act e) ∧ (∃ e, causes act e ∧ ¬ intends act e) := ⟨⟨intended, one, purpose⟩, incidental, other, besideIntention⟩

/-- II-II.64.8, co.. An account of accidental harm must distinguish lack of intention from the omission of care that was due. -/
theorem an_unforeseen_outcome_does_not_settle_the_question_of_due_care
    {A : Type}
    (unintended dueCare culpablyNegligent : A → Prop)
    (event : A)
    (accident : unintended event)
    (diligence : dueCare event)
    (negligence : ∀ a, culpablyNegligent a → ¬ dueCare a) :
    unintended event ∧ ¬ culpablyNegligent event := ⟨accident, fun h => negligence event h diligence⟩

end Aquinas.JusticeAndLife
