import Scholasticism.Aquinas.TertiaBaptismAndTemptation
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Aquinas.TwoTemplePreceptsAndTheMeaningOfPurification

namespace Aquinas.ThePrecursorsCommissionAndTheNameOfHisBaptism

/-- III.38.1, arg. 1. The objection notes that sacramental rites belong to a law. Inferring that John could introduce none requires that introducing such a rite implies giving a new law oneself. -/
theorem the_absence_of_a_new_law_from_john_excludes_his_rite_only_if_instituting_any_rite_requires_giving_a_law_of_ones_own
    {P : Type}
    (john : P)
    (introduces institutesLaw : P → Prop)
    (noLaw : ¬ institutesLaw john)
    (requirement : ∀ p, introduces p → institutesLaw p) :
    ¬ introduces john := fun act => noLaw (requirement _ act)

/-- III.38.1, ad 1. Aquinas calls John’s baptism sacramental in its disposition to Christ’s baptism and denies it is a sacrament in its own right. Lombard IV.2 gives the preparation, visible signification and absence of the proper inward effect. Aquinas adds the resulting qualified relation to Christ’s law. -/
theorem johns_preparatory_rite_can_belong_to_christs_law_without_being_a_proper_sacrament_conferring_its_grace
    {R : Type}
    (john : R)
    (signifies broad proper confers prepares relatedToNewLaw : R → Prop)
    (sign : signifies john)
    (usage : ∀ r, signifies r → broad r)
    (water : ¬ confers john)
    (properEffect : ∀ r, proper r → confers r)
    (preparation : prepares john)
    (relation : ∀ r, prepares r → relatedToNewLaw r) :
    (prepares john ∧ broad john ∧ ¬ proper john) ∧ relatedToNewLaw john := by
  have nature := Lombard.johns_preparatory_washing_is_a_sacrament_in_the_figural_sense john signifies broad proper confers prepares sign usage water properEffect preparation
  exact ⟨nature,relation _ nature.1⟩

/-- III.38.1, arg. 2. The objection likens John to prophets who recalled the people to Moses, citing Malachi. Transferring their restriction to John requires treating the office as uniform with theirs in the relevant respect. -/
theorem the_practice_of_earlier_prophets_would_decide_johns_task_if_every_prophetic_office_had_the_same_practical_limits
    {P : Type}
    (john : P)
    (prophet restrictedToEarlierRites introduces : P → Prop)
    (luke : prophet john)
    (sameOffice : ∀ p, prophet p → restrictedToEarlierRites p)
    (constraint : ∀ p, restrictedToEarlierRites p → ¬ introduces p) :
    ¬ introduces john := constraint _ (sameOffice _ luke)

/-- III.38.1, ad 2. Aquinas appeals to Matthew 11, where John is more than a prophet. His transitional task includes preparing people by action as well as by speech, which defeats a rule restricting all prophets to recalling the old observances. -/
theorem calling_john_a_prophet_leaves_room_for_a_distinct_task_at_the_transition_from_law_to_gospel
    {P : Type}
    (john : P)
    (prophet atTransition leadsToNewLaw : P → Prop)
    (prophecy : prophet john)
    (boundary : atTransition john)
    (mission : ∀ p, atTransition p → leadsToNewLaw p) :
    (prophet john ∧ leadsToNewLaw john) ∧ ¬ (∀ p, prophet p → ¬ leadsToNewLaw p) := ⟨⟨prophecy,mission _ boundary⟩,fun rule => rule _ prophecy (mission _ boundary)⟩

/-- III.38.1, arg. 3. Mark 7 supplies the hand and vessel washings used in the objection. The inference to John’s rite requires that its end already be covered by those washings and that this exhaust the purpose of introducing it. -/
theorem an_abundance_of_existing_washings_makes_an_additional_washing_superfluous_if_all_such_rites_serve_the_already_met_end
    {R : Type}
    (john : R)
    (alreadyCovered fitting : R → Prop)
    (samePurpose : alreadyCovered john)
    (surplus : ∀ r, alreadyCovered r → ¬ fitting r) :
    ¬ fitting john := surplus _ samePurpose

/-- III.38.1, ad 3. Aquinas grants bodily washing in the earlier examples and in John’s rite. He adds a distinct orientation through John’s preaching of repentance. The common material action does not identify the two uses. -/
theorem two_outward_washings_can_be_distinct_by_their_ends_when_one_includes_a_call_to_repentance
    {R : Type}
    (vessel john : R)
    (washes callsToRepentance : R → Prop)
    (ordinary : washes vessel ∧ ¬ callsToRepentance vessel)
    (preaching : washes john ∧ callsToRepentance john) :
    (washes vessel ∧ washes john) ∧ vessel ≠ john := ⟨⟨ordinary.1,preaching.1⟩,fun eq => ordinary.2 (eq ▸ preaching.2)⟩

/-- III.38.1, s. c.. The counterauthority points to Matthew 3’s account of people coming to the holy John and being baptized in the Jordan. The witness establishes an instance of the practice before its fitting ends are considered. -/
theorem matthews_account_provides_a_recipient_baptized_by_john_in_the_jordan
    {P L : Type}
    (john recipient : P)
    (jordan : L)
    (comesTo : P → P → Prop)
    (baptizesAt : P → P → L → Prop)
    (assembly : comesTo recipient john)
    (narrative : baptizesAt john recipient jordan) :
    ∃ p, comesTo p john ∧ baptizesAt john p jordan := ⟨recipient,assembly,narrative⟩

/-- III.38.2, arg. 1. The objection contrasts John’s baptism with Christian baptism never being called Peter’s or Paul’s. It treats the human name as incompatible with a divine commission in every ritual case. -/
theorem denomination_from_the_human_minister_rules_out_a_divine_origin_only_on_a_general_rule_about_naming
    {R : Type}
    (rite : R)
    (divineCommission bearsHumanName : R → Prop)
    (name : bearsHumanName rite)
    (uniformity : ∀ r, divineCommission r → ¬ bearsHumanName r) :
    ¬ divineCommission rite := fun given => uniformity _ given name

/-- III.38.2, ad 1. Aquinas distinguishes human washing in water from the Spirit’s interior action. On his account of naming, one rite can be named for its agent in its own effect while another rite cannot be named for the minister as giver of its principal effect. -/
theorem john_can_supply_the_outward_effect_for_which_his_washing_is_named_while_the_christian_minister_does_not_supply_the_principal_inward_effect
    {R : Type}
    (john christian : R)
    (ministerGivesPrincipal namedForMinister : R → Prop)
    (washing : ministerGivesPrincipal john)
    (inward : ¬ ministerGivesPrincipal christian)
    (naming : ∀ r, namedForMinister r ↔ ministerGivesPrincipal r) :
    (namedForMinister john ∧ ¬ namedForMinister christian) ∧ john ≠ christian := by
  have name := (naming _).mpr washing
  exact ⟨⟨name,fun n => inward ((naming _).mp n)⟩,fun eq => inward (eq ▸ washing)⟩

/-- III.38.2, arg. 2. The objection compares Moses’ signs and Hebrews 2 with John 10:41. Its conclusion relies on restricting who can supply the signs confirming a divinely authorized mission. -/
theorem johns_lack_of_personal_miracles_excludes_a_divine_mission_only_if_confirmation_requires_miracles_by_that_same_person
    {P : Type}
    (john : P)
    (sent worksSign : P → Prop)
    (noSign : ¬ worksSign john)
    (criterion : ∀ p, sent p → worksSign p) :
    ¬ sent john := fun commission => noSign (criterion _ commission)

/-- III.38.2, ad 2. The reply distinguishes the performer of the confirming signs from John, whose instruction is directed to Christ. In the model John’s teaching can stand confirmed despite his lack of personal signs. John 1 supplies a further warrant from Scripture. -/
theorem christs_signs_can_confirm_johns_preparatory_teaching_without_john_performing_such_signs_himself
    {P : Type}
    (john christ : P)
    (worksSign confirmed : P → Prop)
    (pointsTo : P → P → Prop)
    (forerunner : pointsTo john christ)
    (signs : worksSign christ)
    (confirmation : ∀ p q, pointsTo p q → worksSign q → confirmed p)
    (johnsOwn : ¬ worksSign john) :
    confirmed john ∧ ¬ (∀ p, confirmed p → worksSign p) := ⟨confirmation _ _ forerunner signs,fun rule => johnsOwn (rule _ (confirmation _ _ forerunner signs))⟩

/-- III.38.2, arg. 3. The objection searches for a published command in Scripture concerning John’s baptism and infers negatively. The disputed condition is universality of that way of promulgating divine rites. -/
theorem absence_of_a_general_scriptural_precept_excludes_a_divine_institution_only_if_every_such_institution_is_generally_prescribed
    {R : Type}
    (john : R)
    (institution publiclyPrescribed : R → Prop)
    (silence : ¬ publiclyPrescribed john)
    (universal : ∀ r, institution r → publiclyPrescribed r) :
    ¬ institution john := fun sent => silence (universal _ sent)

/-- III.38.2, ad 3. Aquinas cites John’s personal revelation through the Spirit and distinguishes the limited duration of the work from publicly promulgated law. The particular commission contradicts the universal requirement of the objection. -/
theorem a_particular_revelation_for_a_short_lived_rite_can_give_a_commission_without_a_public_precept_for_everyone
    {R : Type}
    (john : R)
    (personallyRevealed commissioned generallyPrescribed : R → Prop)
    (spirit : personallyRevealed john)
    (mission : ∀ r, personallyRevealed r → commissioned r)
    (limited : ¬ generallyPrescribed john) :
    commissioned john ∧ ¬ (∀ r, commissioned r → generallyPrescribed r) := ⟨mission _ spirit,fun all => limited (all _ (mission _ spirit))⟩

/-- III.38.2, s. c.. John 1:33 joins a commission to baptize with water and an instruction about the Spirit’s descent. The verse supplies one sender for both descriptions, whether or not the outward effect exceeds human power. -/
theorem the_sender_in_johns_testimony_gives_both_the_water_commission_and_the_sign_for_recognizing_the_one_who_baptizes_in_the_spirit
    {P : Type}
    (sender john : P)
    (sendsToWash teachesSign : P → P → Prop)
    (mission : sendsToWash sender john)
    (witness : teachesSign sender john) :
    ∃ p, sendsToWash p john ∧ teachesSign p john := ⟨sender,mission,witness⟩

end Aquinas.ThePrecursorsCommissionAndTheNameOfHisBaptism
