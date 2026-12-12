import Scholasticism.Aquinas.FullnessInAnOfficeAndTheWitnessOfThePrecursors
import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.ScripturalWitnessesToTheFirstAdvent
import Scholasticism.Aquinas.EqualLossOfJusticeAndUnequalStrengthOfDesire

namespace Aquinas.TheNumberOfFaultsAndTheLanguageOfThePsalmAndGospel

/-- I-II.82.1, ad 3. The reply gives indirect inclination by removal of a restraint. Restored constraint would exclude the disordered movement. Its actual absence leaves open whether movement occurs, as Augustine’s infant already illustrates. -/
theorem loss_of_a_restraint_can_make_an_act_possible_without_producing_that_act_on_every_occasion
    {S : Type}
    (quiet active : S)
    (restrained movement possible : S → Prop)
    (conditions : ¬ restrained quiet ∧ ¬ restrained active)
    (outcomes : ¬ movement quiet ∧ movement active)
    (opening : ∀ s, ¬ restrained s → possible s)
    (protection : ∀ s, restrained s → ¬ movement s) :
    (possible quiet ∧ ¬ movement quiet) ∧ (possible active ∧ movement active) ∧ (∀ s, movement s → ¬ restrained s) ∧ ¬ (∀ s, possible s → movement s) := by
  have q := opening _ conditions.1
  exact ⟨⟨q,outcomes.1⟩,⟨opening _ conditions.2,outcomes.2⟩,fun s mot r => protection s r mot,fun all => outcomes.1 (all _ q)⟩

/-- I-II.82.2, arg. 1. Augustine on Psalm 50.10 contrasts David’s personal deeds with a child born of the same descent. Lombard’s Magna distinguishes an original stain and proneness to future personal deeds in the Psalm’s plural. -/
theorem the_psalmists_statement_in_the_person_of_humanity_applies_to_an_infant_without_attributing_davids_deeds_to_the_infant
    {P : Type}
    (david infant : P)
    (sharesOrigin inherits prone committedPersonal : P → Prop)
    (births : sharesOrigin david ∧ sharesOrigin infant)
    (bond : ∀ p, sharesOrigin p → inherits p)
    (tendency : ∀ p, inherits p → prone p)
    (history : committedPersonal david ∧ ¬ committedPersonal infant) :
    (inherits david ∧ inherits infant) ∧ (prone infant ∧ ¬ committedPersonal infant) ∧ ¬ (∀ p, inherits p → committedPersonal p) := by
  have i := bond _ births.2
  exact ⟨⟨bond _ births.1,i⟩,⟨tendency _ i,history.2⟩,fun all => history.2 (all _ i)⟩

/-- I-II.82.2, ad 1. The Catena at Matthew 2:20 attributes literal plurality to Jerome and the alternative trope to Remigius. The Summa uses the latter possibility to answer the objection about grammatical number. -/
theorem jeromes_several_seekers_and_the_trope_for_herod_alone_satisfy_different_readings_of_the_same_matthean_plural
    {P R : Type}
    (herod council : P)
    (literal trope : R)
    (plural : R → Prop)
    (designates : R → P → Prop)
    (persons : herod ≠ council)
    (grammar : plural literal ∧ plural trope)
    (many : designates literal herod ∧ designates literal council)
    (one : ∀ p, designates trope p ↔ p = herod) :
    (∃ x y, designates literal x ∧ designates literal y ∧ x ≠ y) ∧ (designates trope herod ∧ ¬ designates trope council) ∧ ¬ (∀ r, plural r → ∃ x y, designates r x ∧ designates r y ∧ x ≠ y) := by
  refine ⟨⟨herod,council,many.1,many.2,persons⟩,⟨(one _).mpr rfl,fun h => persons ((one _).mp h).symm⟩,?_⟩
  intro all
  obtain ⟨x,y,hx,hy,d⟩ := all _ grammar.2
  exact d (((one _).mp hx).trans ((one _).mp hy).symm)

/-- I-II.82.2, ad 1. Aquinas names pride, disobedience and gluttony as deformities of the first deed. Lombard II.21 illustrates the wider distinction by giving one proposed eating the objects of gluttony, vainglory and immoderate acquisition. The violation of a precept is a further premise. -/
theorem several_inducements_attaching_to_one_eating_and_actual_disobedience_supply_distinct_explanations_of_plural_description
    {A O : Type}
    (eating : A)
    (food rank knowledge : O)
    (proposed : A → O → Prop)
    (gluttonous vainglorious excessiveAcquisition avaricious monetary : O → Prop)
    (violates disobedient : A → Prop)
    (three : proposed eating food ∧ proposed eating rank ∧ proposed eating knowledge)
    (appetite : gluttonous food)
    (glory : vainglorious rank)
    (acquisition : excessiveAcquisition knowledge)
    (wide : ∀ item, excessiveAcquisition item → avaricious item)
    (immaterial : ¬ monetary knowledge)
    (prohibition : violates eating)
    (breach : ∀ a, violates a → disobedient a) :
    disobedient eating ∧ (∃ x, proposed eating x ∧ gluttonous x) ∧ (∃ x, proposed eating x ∧ vainglorious x) ∧ (∃ x, proposed eating x ∧ avaricious x ∧ ¬ monetary x) := by
  have h := Lombard.the_three_inducements_at_genesis_do_not_require_three_outward_acts_or_a_monetary_object_for_avarice eating food rank knowledge proposed gluttonous vainglorious excessiveAcquisition avaricious monetary three appetite glory acquisition wide immaterial
  exact ⟨breach _ prohibition,h.1,h.2.1,h.2.2.1⟩

/-- I-II.82.2, s. c.. In the Gospel lecture Aquinas considers the whole kind of sin and the one common fault. The Leonine main text says that the world’s sin is original and several witnesses say it is called original. The common application leaves personal faults within the remedy. -/
theorem the_gloss_that_names_original_sin_and_the_reading_of_the_whole_kind_of_sin_allow_a_remedy_wider_than_the_fault_common_to_every_person
    {F P : Type}
    (inherited personal : F)
    (agent other : P)
    (reaches : F → P → Prop)
    (sufficient : F → Prop)
    (moreExtensive : F → F → Prop)
    (sharedDegree particularDegree : Nat)
    (namesCommon : F → Prop)
    (world : ∀ x, reaches inherited x)
    (individual : ∀ x, reaches personal x → x = agent)
    (another : other ≠ agent)
    (greaterVoluntariness : sharedDegree < particularDegree)
    (both : sufficient inherited ∧ sufficient personal)
    (extent : ∀ x y, (∀ u, reaches y u → reaches x u) → (∃ u, reaches x u ∧ ¬ reaches y u) → moreExtensive x y)
    (gloss : namesCommon inherited) :
    (namesCommon inherited ∧ moreExtensive inherited personal) ∧ (sufficient personal ∧ personal ≠ inherited) ∧ ¬ (∀ f, sufficient f → f = inherited) := by
  have h := Aquinas.ScripturalWitnessesToTheFirstAdvent.a_worldwide_remedy_can_include_personal_faults_even_when_the_common_fault_has_priority inherited personal agent other reaches sufficient moreExtensive sharedDegree particularDegree world individual another greaterVoluntariness both extent
  exact ⟨⟨gloss,h.1.2.1⟩,⟨both.2,Ne.symm h.1.1⟩,h.2⟩

/-- I-II.82.3, arg. 2. Aquinas’s Romans lecture explains the words through the law by two possibilities, disclosure of disorders and their occasional increase. Lombard’s treatment of the command against coveting supplies a moral command whose transgression is consistent with its goodness. -/
theorem a_prohibition_can_disclose_what_is_wrong_and_occasion_its_increase_without_teaching_the_wrong_it_discloses
    {P C : Type}
    (hearer : P)
    (coveting : C)
    (bound fulfills violates : P → C → Prop)
    (grace : P → Prop)
    (good moral ceremonial discloses teachesWrong occasion : C → Prop)
    (precept : good coveting)
    (obligation : bound hearer coveting)
    (unaided : ¬ grace hearer)
    (required : ∀ p, fulfills p coveting → grace p)
    (failure : ∀ p, bound p coveting → ¬ fulfills p coveting → violates p coveting)
    (matter : moral coveting)
    (distinction : ∀ c, moral c → ¬ ceremonial c)
    (instruction : ∀ c, good c → discloses c ∧ ¬ teachesWrong c)
    (circumstance : occasion coveting) :
    (discloses coveting ∧ violates hearer coveting) ∧ (occasion coveting ∧ ¬ teachesWrong coveting) ∧ ¬ (∀ c, occasion c → teachesWrong c) := by
  have h := Lombard.the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command hearer coveting bound fulfills violates grace good moral ceremonial precept obligation unaided required failure matter distinction
  have teach := instruction _ h.1.1
  exact ⟨⟨teach.1,h.1.2.2⟩,⟨circumstance,teach.2⟩,fun all => teach.2 (all _ circumstance)⟩

/-- I-II.82.4, co.. Anselm chapter 24 tests whether a later parental offense could increase the original deprivation by taking away still more of the same justice. Absence of every item leaves nothing of that endowment to remove. This does not decide every other possible consequence of parental conduct. -/
theorem a_later_parent_cannot_subtract_additional_justice_from_a_child_whose_original_endowment_is_already_entirely_wanting
    {Gift : Type}
    (due : Gift → Prop)
    (before after : Gift → Prop)
    (witness : Gift)
    (endowment : due witness)
    (total : ∀ x, due x → ¬ before x)
    (onlyRemoval : ∀ x, after x → before x) :
    (∀ x, due x → ¬ after x) ∧ ¬ (∃ x, due x ∧ before x ∧ ¬ after x) ∧ (due witness ∧ ¬ before witness ∧ ¬ after witness) := by
  have none := fun x hx ha => total x hx (onlyRemoval x ha)
  exact ⟨none,fun ⟨x,hx,hb,_⟩ => total x hx hb,⟨endowment,total _ endowment,none _ endowment⟩⟩

/-- I-II.82.2, ad 1. Aquinas on Psalm 50 distinguishes the wording conceived me from brought me forth. His reference to sanctification in the womb has concrete witnesses in the Tertia. Jeremiah and John exemplify the possibility of prenatal grace; the Psalm lecture applies the delivered wording to David individually. -/
theorem a_prenatal_remedy_makes_being_conceived_in_the_condition_and_being_delivered_in_the_condition_distinct_propositions
    {P : Type}
    (jeremiah john david : P)
    (expresslySanctified promisedSpirit prenatalGrace conceivedIn deliveredIn : P → Prop)
    (jeremiahText : expresslySanctified jeremiah)
    (luke : promisedSpirit john)
    (firstReading : ∀ p, expresslySanctified p → prenatalGrace p)
    (secondReading : ∀ p, promisedSpirit p → prenatalGrace p)
    (origin : conceivedIn jeremiah)
    (remedy : ∀ p, prenatalGrace p → ¬ deliveredIn p)
    (davidic : deliveredIn david) :
    (conceivedIn jeremiah ∧ ¬ deliveredIn jeremiah) ∧ (prenatalGrace john ∧ deliveredIn david) ∧ ¬ (∀ p, conceivedIn p → deliveredIn p) := by
  have h := Aquinas.FullnessInAnOfficeAndTheWitnessOfThePrecursors.the_prophecies_distinguish_jeremiahs_express_sanctification_and_johns_promised_fullness_of_the_spirit jeremiah john expresslySanctified promisedSpirit prenatalGrace jeremiahText luke firstReading secondReading
  have n := remedy _ h.1.2
  exact ⟨⟨origin,n⟩,⟨h.2.2,davidic⟩,fun all => n (all _ origin)⟩

end Aquinas.TheNumberOfFaultsAndTheLanguageOfThePsalmAndGospel
