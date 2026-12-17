import Scholasticism.Aquinas.TheOrderOfTheHouseAndTheScopeOfProvidence

namespace Aquinas.Prima

/-- ST I. 103.2, arg. 1 The patient and the form received. -/
theorem the_health_attained_in_a_patient_supplies_one_mode_of_attainment_but_cannot_exhaust_what_is_attainable
    (Good : Type)
    (health field : Good)
    (attained inheres : Good → Prop)
    (cure : attained health ∧ inheres health)
    (purchase : attained field ∧ ¬ inheres field)
    : health ≠ field ∧ ¬ (∀ g, attained g → inheres g) ∧ ¬ (∀ g, attained g → ¬ inheres g) := by
  exact ⟨fun e => purchase.2 (e ▸ cure.2),fun all => purchase.2 (all _ purchase.1),fun all => all _ cure.1 cure.2⟩

/-- ST I. 103.2, arg. 2 How far the division in the Ethics extends. -/
theorem aristotles_distinction_of_activities_and_products_in_the_arts_does_not_classify_every_object_represented_by_an_artifact_as_its_product
    (Thing : Type)
    (image hero : Thing)
    (produces represents : Thing → Thing → Prop)
    (portrait : represents image hero)
    (independent : ¬ produces image hero)
    : (represents image hero ∧ ¬ produces image hero) ∧ ¬ (∀ x y, represents x y → produces x y) := by
  exact ⟨⟨portrait,independent⟩,fun all => independent (all _ _ portrait)⟩

/-- ST I. 103.2, arg. 3 Augustine on peace. -/
theorem peace_as_the_tranquillity_of_an_internal_order_need_not_be_the_last_end_of_every_good_in_that_order
    (Good : Type)
    (peace finalGood : Good)
    (internal : Good → Prop)
    (orderedTo : Good → Good → Prop)
    (within : internal peace)
    (further : orderedTo peace finalGood)
    (external : ¬ internal finalGood)
    : peace ≠ finalGood ∧ ¬ (∀ x y, internal x → orderedTo x y → internal y) := by
  exact ⟨fun e => external (e ▸ within),fun all => external (all _ _ within further)⟩

/-- ST I. 103.2, s. c. The wording on which the contrary turns. -/
theorem the_reflexive_reading_of_proverbs_makes_the_maker_the_end_when_joined_to_his_distinction_from_every_created_thing
    (Being : Type)
    (god creature : Being)
    (created right : Being → Prop)
    (forWhom : Being → Being → Prop)
    (creation : created creature)
    (reading : ∀ x, created x → forWhom x god)
    (transcendence : ¬ created god)
    (greekWitness : right creature)
    : (∃ y, ¬ created y ∧ forWhom creature y) ∧ (right creature ∧ creature ≠ god) := by
  exact ⟨⟨god,transcendence,reading _ creation⟩,⟨greekWitness,fun e => transcendence (e ▸ creation)⟩⟩

/-- ST I. 103.2, co. Why the good transcends the whole created order. -/
theorem the_universal_end_cannot_be_any_particular_created_good_if_the_former_is_good_by_essence_and_the_latter_by_participation
    (Thing : Type)
    (endGood : Thing)
    (created participates essentialGood : Thing → Prop)
    (endNature : essentialGood endGood)
    (creatures : ∀ x, created x → participates x)
    (received : ∀ x, participates x → ¬ essentialGood x)
    : ¬ created endGood ∧ (∀ x, created x → x ≠ endGood) := by
  have n := the_universal_final_good_transcends_created_goods Thing endGood created participates essentialGood endNature creatures received
  exact ⟨n,fun x hx e => n (e ▸ hx)⟩

/-- ST I. 103.2, ad 1 Three ways of attaining a good. -/
theorem a_buyer_attaining_an_existing_field_and_a_builder_producing_a_house_distinguish_possession_from_production_as_well_as_inherence
    (Good : Type)
    (health house field : Good)
    (attained inheres produced owned : Good → Prop)
    (patient : attained health ∧ inheres health)
    (building : attained house ∧ produced house)
    (purchase : attained field ∧ owned field ∧ ¬ produced field ∧ ¬ inheres field)
    : (inheres health ∧ produced house ∧ owned field) ∧ ¬ (∀ g, attained g → (inheres g ∨ produced g)) := by
  exact ⟨⟨patient.2,building.2,purchase.2.1⟩,fun all => (all _ purchase.1).elim purchase.2.2.2 purchase.2.2.1⟩

/-- ST I. 103.2, ad 2 A player, a house and the image of Hercules. -/
theorem the_activity_of_the_player_and_the_builders_product_leave_room_for_the_distinct_original_represented_in_an_image
    (Thing : Type)
    (performance house portrait hero : Thing)
    (immediate produced : Thing → Prop)
    (depicts : Thing → Thing → Prop)
    (arts : immediate performance ∧ produced house)
    (representation : depicts portrait hero)
    (original : ¬ produced hero ∧ ¬ immediate hero)
    : (immediate performance ∧ produced house ∧ depicts portrait hero) ∧ ¬ (∀ a b, depicts a b → (immediate b ∨ produced b)) := by
  exact ⟨⟨arts.1,arts.2,representation⟩,fun all => (all _ _ representation).elim original.2 original.1⟩

/-- ST I. 103.2, ad 3 Aristotle’s army and its commander. -/
theorem the_armys_internal_order_can_be_a_good_while_its_ordering_to_the_commander_prevents_it_from_being_the_last_end
    (Good : Type)
    (formation commander : Good)
    (inArmy : Good → Prop)
    (forSake : Good → Good → Prop)
    (order : inArmy formation)
    (direction : forSake formation commander)
    (asymmetry : ¬ forSake commander formation)
    : formation ≠ commander ∧ (∃ g, inArmy g ∧ forSake g commander) ∧ ¬ (∀ x y, forSake x y → forSake y x) := by
  exact ⟨fun e => asymmetry (e ▸ direction),⟨formation,order,direction⟩,fun all => asymmetry (all _ _ direction)⟩

end Aquinas.Prima
