import Scholasticism.Aquinas.JusticeAndBodilyGoods

namespace Aquinas.JusticeAndPossession

/-- II-II.66.1, co.. Genesis 1 grounds human use of other creatures under a distinction between human administration and God’s dominion over their being. -/
theorem power_to_use_a_created_thing_does_not_imply_power_over_its_nature
    {G : Type}
    (humanUse humanGivesNature : G → Prop)
    (creature : G)
    (creation : humanUse creature)
    (dependenceOnGod : ¬ humanGivesNature creature) :
    ¬ (∀ g, humanUse g → humanGivesNature g) := fun h => dependenceOnGod (h creature creation)

/-- II-II.66.2, co.. A private manager can administer something whose use remains available for neighbors in need. -/
theorem private_administration_and_common_use_can_coexist
    {G : Type}
    (privatelyManaged sharedInNeed : G → Prop)
    (good : G)
    (administration : privatelyManaged good)
    (sharing : sharedInNeed good) :
    ¬ (∀ g, privatelyManaged g → ¬ sharedInNeed g) := fun h => h good administration sharing

/-- II-II.66.3, co.. Theft in the article includes an appropriation contrary to the person’s right, so it cannot be inferred from mere possession of another’s thing. -/
theorem receiving_anothers_good_with_authorization_excludes_unjust_appropriation
    {A : Type}
    (possessesAnother authorized unjustAppropriation theft : A → Prop)
    (deposit : A)
    (custody : possessesAnother deposit)
    (permission : authorized deposit)
    (title : ∀ a, authorized a → ¬ unjustAppropriation a)
    (offense : ∀ a, theft a → unjustAppropriation a) :
    possessesAnother deposit ∧ ¬ theft deposit := ⟨custody, fun h => title deposit permission (offense deposit h)⟩

/-- II-II.66.4, co.. Aquinas distinguishes theft and robbery through different ways a person can suffer an involuntary taking. -/
theorem ignorance_and_compulsion_are_different_grounds_of_involuntariness
    {A G : Type}
    (reasonForInvoluntary : A → G)
    (theft robbery : A)
    (ignorance compulsion : G)
    (one : reasonForInvoluntary theft = ignorance)
    (other : reasonForInvoluntary robbery = compulsion)
    (distinction : ignorance ≠ compulsion) :
    theft ≠ robbery := fun h => distinction (one.symm.trans ((congrArg reasonForInvoluntary h).trans other))

/-- II-II.66.5, co.. The first of the article’s two reasons concerns what belongs to another, independent of its further discussion of fraud. -/
theorem unauthorized_appropriation_infringes_the_neighbors_due
    {A P : Type}
    (appropriates violatesDue : A → P → Prop)
    (rightful : A → Prop)
    (act : A)
    (owner : P)
    (taking : appropriates act owner)
    (title : ∀ a p, appropriates a p → violatesDue a p)
    (justice : ∀ a p, rightful a → ¬ violatesDue a p) :
    ¬ rightful act := fun h => justice act owner h (title act owner taking)

/-- II-II.66.6, co.. Aquinas repeats for theft the argument from injustice to an injury opposed to charity. -/
theorem injury_to_the_neighbor_conflicts_with_charitys_willing_the_neighbors_good
    {A P : Type}
    (theft harmsProperty : A → P → Prop)
    (contraryToCharity : A → Prop)
    (act : A)
    (person : P)
    (wrong : theft act person)
    (damage : ∀ a p, theft a p → harmsProperty a p)
    (charity : ∀ a p, harmsProperty a p → contraryToCharity a) :
    contraryToCharity act := charity act person (damage act person wrong)

/-- II-II.66.7, co.. Aquinas grounds the prior claim of life’s necessities in the natural destination of external goods, giving a limit to unrestricted exclusive use. -/
theorem private_title_does_not_cancel_a_duty_of_aid_in_extreme_need
    {G P : Type}
    (privateTitle surplus : G → Prop)
    (extremeNeed : P → Prop)
    (owedForRelief : G → P → Prop)
    (goods : G)
    (neighbor : P)
    (property : privateTitle goods)
    (abundance : surplus goods)
    (necessity : extremeNeed neighbor)
    (naturalDestination : ∀ g p, surplus g → extremeNeed p → owedForRelief g p) :
    privateTitle goods ∧ owedForRelief goods neighbor := ⟨property, naturalDestination goods neighbor abundance necessity⟩

/-- II-II.66.8, co.. The agent’s office is distinct from the ground required to justify a taking, so an official may also owe restitution. -/
theorem public_office_does_not_make_an_unjust_seizure_just
    {A : Type}
    (officialTaking violatesDue owesReturn : A → Prop)
    (act : A)
    (office : officialTaking act)
    (wrong : violatesDue act)
    (repair : ∀ a, violatesDue a → owesReturn a) :
    ∃ a, officialTaking a ∧ owesReturn a := ⟨act, office, repair act wrong⟩

/-- II-II.66.9, co.. Aquinas distinguishes the loss of a good from the added injury to the person who suffers compulsion. -/
theorem an_added_injury_to_the_person_can_distinguish_two_losses_of_property
    {A : Type}
    (losesProperty suffersPersonalInjury : A → Prop)
    (violentTaking : A)
    (loss : losesProperty violentTaking)
    (injury : suffersPersonalInjury violentTaking) :
    ¬ (∀ a, losesProperty a → ¬ suffersPersonalInjury a) := fun h => h violentTaking loss injury

end Aquinas.JusticeAndPossession
