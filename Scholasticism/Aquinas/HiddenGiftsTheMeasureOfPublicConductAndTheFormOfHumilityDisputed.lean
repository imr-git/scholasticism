import Scholasticism.Aquinas.InvoluntaryHumiliationTheChosenGoodAndTheHopeOfAssistanceDisputed

namespace Aquinas.HiddenGiftsTheMeasureOfPublicConductAndTheFormOfHumilityDisputed

/-- II-II.161.3, arg. 1. The objection treats humility toward a neighbor as though it must give that neighbor the worship due to God alone. Reverence for a good found in someone else can differ from the worship reserved to God. -/
theorem the_reservation_of_divine_worship_excludes_human_reverence_only_if_all_reverence_has_the_same_object_and_mode
    {P : Type}
    (receivesReverence receivesLatria : P → Prop)
    (neighbor god : P)
    (respect : receivesReverence neighbor)
    (reserved : ∀ p, receivesLatria p → p = god)
    (creature : neighbor ≠ god) :
    receivesReverence neighbor ∧ ¬ receivesLatria neighbor := ⟨respect,fun h => creature (reserved neighbor h)⟩

/-- II-II.161.3, arg. 2. The objection invokes Augustine’s requirement of truth for someone of high rank. A gift that the officeholder recognizes in a neighbor can differ from a gift present in the officeholder. Recognizing both requires no false denial of an actual good. -/
theorem a_preeminent_office_is_compatible_with_another_persons_having_a_good_its_holder_lacks
    {P G : Type}
    (hasGift : P → G → Prop)
    (official neighbor : P)
    (hidden evident : G)
    (other : hasGift neighbor hidden ∧ ¬ hasGift official hidden)
    (own : hasGift official evident) :
    ∃ g, hasGift neighbor g ∧ ¬ hasGift official g ∧ (∃ h, hasGift official h) := Aquinas.HumilityAndAspiration.recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself hasGift official neighbor hidden evident other own

/-- II-II.161.3, arg. 3. The objection cites Augustine’s warning that a superior can undermine the office. Only outward acts whose form has those effects fall under that warning. Inward esteem can remain appropriate without making the gesture. -/
theorem a_public_gesture_that_would_impair_the_good_of_others_does_not_make_every_inward_act_of_humility_harmful
    {A : Type}
    (humble jeopardizesOffice : A → Prop)
    (inward outwardAct : A)
    (esteem : humble inward ∧ ¬ jeopardizesOffice inward)
    (gesture : humble outwardAct ∧ jeopardizesOffice outwardAct) :
    (∃ a, humble a ∧ jeopardizesOffice a) ∧ ¬ (∀ a, humble a → jeopardizesOffice a) := ⟨⟨outwardAct,gesture⟩,fun h => esteem.2 (h inward esteem.1)⟩

def hasIllustrativeGift (person gift : Bool) : Prop := person = gift

theorem mutual_esteem_in_philippians_is_consistent_when_the_ground_of_comparison_is_indexed_to_a_particular_good :
    (∀ p q : Bool, p ≠ q → ∃ g, hasIllustrativeGift q g ∧ ¬ hasIllustrativeGift p g) ∧
    ¬ (∃ rank : Bool → Nat, rank false < rank true ∧ rank true < rank false) := by
  constructor
  · intro p q h
    exact ⟨q,rfl,h⟩
  · rintro ⟨rank,up,down⟩
    exact (Nat.lt_irrefl _) (Nat.lt_trans up down)

/-- II-II.161.3, ad 1. The reply reads First Peter as giving a reason to honor a human creature for God’s sake. The special worship of God remains reserved. The honor directed to the person under the description of a received gift does not confer that worship. -/
theorem reverence_for_a_gift_in_a_neighbor_preserves_the_reservation_of_latria_to_god
    {P G : Type}
    (givenByGod : G → Prop)
    (possesses : P → G → Prop)
    (honorGiftIn : P → Prop)
    (receivesLatria : P → Prop)
    (neighbor god : P)
    (gift : G)
    (giftOfGod : givenByGod gift)
    (possession : possesses neighbor gift)
    (reverence : ∀ p g, possesses p g → givenByGod g → honorGiftIn p)
    (reserve : ∀ p, receivesLatria p → p = god)
    (distinction : neighbor ≠ god) :
    honorGiftIn neighbor ∧ ¬ receivesLatria neighbor := ⟨reverence neighbor gift possession giftOfGod,fun h => distinction (reserve neighbor h)⟩

/-- II-II.161.3, ad 2. The Philippians gloss distinguishes genuine recognition of a possibility from pretending to believe that the other is superior. A state compatible with the evidence where another has a hidden good suffices for that possibility. If the same evidence also permits its absence it does not compel either factual verdict. -/
theorem an_unseen_good_in_another_can_be_genuinely_possible_given_what_one_knows_without_asserting_that_it_is_present
    {W : Type}
    (compatible hasHiddenGood : W → Prop)
    (first second : W)
    (witness : compatible first ∧ hasHiddenGood first)
    (other : compatible second ∧ ¬ hasHiddenGood second) :
    (∃ w, compatible w ∧ hasHiddenGood w) ∧ ¬ (∀ w, compatible w → hasHiddenGood w) ∧ ¬ (∀ w, compatible w → ¬ hasHiddenGood w) := ⟨⟨first,witness⟩,fun h => other.2 (h second other.1),fun h => h first witness.1 witness.2⟩

/-- II-II.161.3, ad 3. The reply distinguishes consideration for another’s welfare when choosing an outward sign from responsibility for a fault another person takes occasion to commit. The earlier theorem on scandal supplies the latter distinction. -/
theorem another_person_may_take_offense_at_an_appropriate_act_without_the_actor_giving_culpable_scandal
    {A : Type}
    (upright occasionTaken givesCulpableOccasion : A → Prop)
    (act : A)
    (conduct : upright act)
    (reaction : occasionTaken act)
    (uprightness : ∀ a, upright a → ¬ givesCulpableOccasion a) :
    occasionTaken act ∧ ¬ givesCulpableOccasion act := Aquinas.CharityAndScandal.a_person_can_take_offense_at_anothers_good_act upright occasionTaken givesCulpableOccasion act conduct reaction uprightness

/-- II-II.161.4, arg. 1. The objection infers that humility is theological because reverence for God gives it its ground. The distinction already established for religion supplies a counterexample to identifying an ultimate end with an immediate object in every virtue. -/
theorem acting_for_the_sake_of_god_does_not_alone_specify_a_theological_virtues_immediate_object
    {V : Type}
    (directedToGod hasGodForObject : V → Prop)
    (religion : V)
    (divineEnd : directedToGod religion)
    (distinction : ¬ hasGodForObject religion) :
    ¬ (∀ v, directedToGod v → hasGodForObject v) := Aquinas.EndsOfOfferingAndMeasuresOfReligiousPraiseDisputed.religion_provides_a_counterexample_to_identifying_every_divine_end_with_a_direct_divine_object directedToGod hasGodForObject religion divineEnd distinction

/-- II-II.161.4, arg. 2. The objection assigns humility to the irascible and temperance to the concupiscible. Its negative conclusion assumes alliance follows the seat of a virtue as well as its manner of regulating desire. -/
theorem a_difference_of_appetitive_powers_only_excludes_alliance_if_every_allied_virtue_must_share_the_same_power
    {V F : Type}
    (seat : V → F)
    (allied : V → V → Prop)
    (humility temperance : V)
    (different : seat humility ≠ seat temperance)
    (exclusivity : ∀ v w, allied v w → seat v = seat w) :
    ¬ allied humility temperance := fun h => different (exclusivity humility temperance h)

/-- II-II.161.4, arg. 3. The objector reasons from magnanimity’s membership under fortitude. The same arduous good may present one virtue with an impetus to regulate and another with a tendency to despair. Shared matter alone need not decide the formal grouping. -/
theorem shared_matter_would_require_the_same_cardinal_alliance_only_if_matter_determined_the_alliance
    {V M C : Type}
    (matter : V → M)
    (familyOf : V → C)
    (humility magnanimity : V)
    (sameMatter : matter humility = matter magnanimity)
    (distinctAlliance : familyOf humility ≠ familyOf magnanimity) :
    ¬ (∀ v w, matter v = matter w → familyOf v = familyOf w) := fun h => distinctAlliance (h humility magnanimity sameMatter)

/-- II-II.161.4, s. c.. The contrary cites Origen’s Greek term metriotes, measure. In Aquinas’s account the special restraint of immoderate hope gives it the mode that grounds an alliance with temperance. -/
theorem origens_measure_of_spirit_explains_humilitys_alliance_under_the_mode_of_temperance
    {V : Type}
    (restrains sharesMode allied : V → Prop)
    (humility : V)
    (limit : restrains humility)
    (measure : ∀ v, restrains v → sharesMode v)
    (alliance : ∀ v, sharesMode v → allied v) :
    allied humility := Aquinas.HumilityAndAspiration.humility_can_be_allied_to_temperance_through_its_restraining_mode restrains sharesMode allied humility limit measure alliance

/-- II-II.161.4, ad 1. Aquinas invokes the causal role of the theological virtues. A virtue caused by reverence can regulate another immediate object. This exhibits the distinction between being a cause and furnishing an immediate object. -/
theorem a_theological_cause_of_a_moral_virtue_can_differ_from_that_virtues_immediate_field_of_action
    {V O : Type}
    (causedByReverence : V → Prop)
    (immediate : V → O)
    (humility : V)
    (ownAspiration god : O)
    (source : causedByReverence humility)
    (field : immediate humility = ownAspiration)
    (distinction : ownAspiration ≠ god) :
    ∃ v, causedByReverence v ∧ immediate v ≠ god := ⟨humility,source,fun h => distinction (field.symm.trans h)⟩

/-- II-II.161.4, ad 2. The reply appeals to formal mode in assigning secondary virtues. The earlier work on clemency first exhibited this structure. Instantiating that result for the restraint of aspiration supplies a witness outside the principal tactile domain. -/
theorem the_earlier_classification_by_mode_includes_an_allied_virtue_without_the_principal_virtues_tactile_matter
    {V : Type}
    (restrains tactile allied : V → Prop)
    (humility : V)
    (limit : restrains humility)
    (arduous : ¬ tactile humility)
    (alliance : ∀ v, restrains v → allied v) :
    ∃ v, allied v ∧ ¬ tactile v := Aquinas.PartsOfTemperance.clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter restrains tactile allied humility limit arduous alliance

/-- II-II.161.4, ad 3. The reply places magnanimity with fortitude through firmness and humility with temperance through restraint. Distinct family names then exclude identity despite the common matter of the arduous good. -/
theorem fortitudes_firmness_and_temperances_restraint_distinguish_the_two_alliances_in_the_same_matter
    {V C M : Type}
    (grouped : V → C)
    (matter : V → M)
    (humility magnanimity : V)
    (temperance fortitude : C)
    (common : matter humility = matter magnanimity)
    (restrains : grouped humility = temperance)
    (firm : grouped magnanimity = fortitude)
    (distinct : temperance ≠ fortitude) :
    matter humility = matter magnanimity ∧ humility ≠ magnanimity := ⟨common,fun eq => distinct (restrains.symm.trans ((congrArg grouped eq).trans firm))⟩

end Aquinas.HiddenGiftsTheMeasureOfPublicConductAndTheFormOfHumilityDisputed
