import Scholasticism.Aquinas.WorldlyAdherenceAndNamesAppliedToCreatedThings
import Scholasticism.Lombard.MatterLightAndWordArguments
import Scholasticism.Lombard.FirmamentAndSabbathArguments
import Scholasticism.Aquinas.SubstantialBearersAndDimensiveQuantity

namespace Aquinas.Prima

/-- ST I. 66.1, arg. 1 Was the earth already there?. -/
theorem the_description_of_earth_as_unformed_implies_an_earlier_unformed_stage_only_when_applied_to_a_subject_existing_then
    (Kind : Type)
    (first later : Kind)
    (instant : Kind → Nat)
    (describedAsUnformed adorned : Kind → Prop)
    (genesis : describedAsUnformed first)
    (contrast : ∀ t, describedAsUnformed t → ¬ adorned t)
    (completion : adorned later)
    (succession : instant first < instant later)
    : (¬ adorned first ∧ adorned later) ∧ (∃ x y, instant x < instant y ∧ ¬ adorned x ∧ adorned y) := by
  have n := contrast _ genesis
  exact ⟨⟨n,completion⟩,⟨first,later,succession,n,completion⟩⟩

/-- ST I. 66.1, arg. 2 What can an imitation establish?. -/
theorem imitation_of_the_first_cause_by_nature_transfers_earlier_potentiality_only_if_the_mode_of_production_is_also_shared
    (Kind : Type)
    (nature creation : Kind)
    (imitates : Kind → Kind → Prop)
    (needsEarlier : Kind → Prop)
    (analogy : imitates nature creation)
    (physical : needsEarlier nature)
    (transfer : ∀ x y, imitates x y → needsEarlier x → needsEarlier y)
    : needsEarlier creation ∧ (¬ needsEarlier creation → ¬ (∀ x y, imitates x y → needsEarlier x → needsEarlier y)) := by
  exact ⟨transfer _ _ analogy physical,fun n all => n (all _ _ analogy physical)⟩

/-- ST I. 66.1, arg. 3 A comparison with the Eucharist. -/
theorem the_sacramental_example_would_establish_matter_without_form_only_if_relative_dignity_orders_these_two_separabilities
    (Kind : Type)
    (accident matter : Kind)
    (dignity : Kind → Nat)
    (canLackCorrelate : Kind → Prop)
    (sacrament : canLackCorrelate accident)
    (ranking : dignity accident < dignity matter)
    (transfer : ∀ x y, dignity x < dignity y → canLackCorrelate x → canLackCorrelate y)
    : canLackCorrelate matter ∧ accident ≠ matter := by
  exact ⟨transfer _ _ ranking sacrament,fun e => (Nat.ne_of_lt ranking) (congrArg dignity e)⟩

/-- ST I. 66.1, s. c. 1 The perfection of the works. -/
theorem the_perfection_of_the_maker_rules_out_an_unfinished_stage_only_if_every_such_stage_testifies_to_a_defective_maker
    (Person Kind : Type)
    (god : Person)
    (workOf : Kind → Person)
    (unfinished : Kind → Prop)
    (imperfect : Person → Prop)
    (divine : ¬ imperfect god)
    (testimony : ∀ x, unfinished x → imperfect (workOf x))
    : ∀ x, workOf x = god → ¬ unfinished x := by
  intro x made h
  exact divine (made ▸ testimony _ h)

/-- ST I. 66.1, s. c. 2 The scope of chaos. -/
theorem the_absence_of_a_later_distinction_implies_absolute_chaos_only_if_it_excludes_every_earlier_difference
    (Kind : Type)
    (heaven earth : Kind)
    (whollyConfused : Prop)
    (distinction : heaven ≠ earth)
    (oldChaos : whollyConfused → (∀ x y, (x : Kind) = y))
    : ¬ whollyConfused ∧ (∃ x y, (x : Kind) ≠ y) := by
  exact ⟨fun h => distinction (oldChaos h _ _),⟨heaven,earth,distinction⟩⟩

/-- ST I. 66.1, co. A contradiction concerning duration. -/
theorem the_duration_of_a_wholly_unformed_actual_subject_would_require_it_to_have_and_lack_every_ground_of_actuality
    (Kind : Type)
    (matter : Kind)
    (atTime hasForm : Kind → Nat → Prop)
    (beforeDistinction : Nat → Prop)
    (actual : ∀ x t, atTime x t → hasForm x t)
    : ¬ (∃ t, beforeDistinction t ∧ atTime matter t ∧ ¬ hasForm matter t) := by
  have n := absolutely_formless_matter_cannot_exist_earlier Kind Nat matter atTime hasForm actual
  rintro ⟨t,_,e,f⟩
  exact n ⟨t,e,f⟩

/-- ST I. 66.1, co. Why an original common body cannot explain generation. -/
theorem a_persisting_original_substantial_form_would_make_each_later_form_an_accidental_modification_of_an_already_actual_substance
    (Kind : Type)
    (birth : Kind)
    (sameSubstance accidental substantial : Kind → Prop)
    (generation : substantial birth)
    (accidentalWhenUnchanged : ∀ t, sameSubstance t → accidental t)
    (opposed : ∀ t, accidental t → ¬ substantial t)
    : ¬ sameSubstance birth ∧ ¬ (∀ t, sameSubstance t) := by
  have n := fun h => opposed _ (accidentalWhenUnchanged _ h) generation
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 66.1, co. Distinguishing the patristic readings. -/
theorem an_absence_of_ornament_can_precede_its_acquisition_while_the_same_initial_earth_already_has_a_substantial_form
    (Person Kind : Type)
    (initial later : Person)
    (substantial verdure : Kind)
    (has : Person → Kind → Prop)
    (time : Person → Nat)
    (firstForm : has initial substantial)
    (bare : ¬ has initial verdure)
    (subsequent : has later verdure)
    (earlier : time initial < time later)
    : ((∃ f, has initial f) ∧ substantial ≠ verdure) ∧ (time initial < time later ∧ has later verdure) := by
  exact ⟨Lombard.lack_of_a_differentiated_form_need_not_leave_matter_without_any_form initial substantial verdure has firstForm bare,earlier,subsequent⟩

/-- ST I. 66.1, co. The order of sound and song. -/
theorem material_priority_and_priority_in_mosess_account_can_hold_together_without_an_interval_before_the_formed_thing
    (Kind : Type)
    (material formed : Kind)
    (fromMaterial : Kind → Kind → Prop)
    (made told : Kind → Nat)
    (origin : fromMaterial formed material)
    (asymmetry : ¬ fromMaterial material formed)
    (together : made material = made formed)
    (sequence : told material < told formed)
    : (material ≠ formed ∧ made material = made formed) ∧ told material < told formed ∧ ¬ (∀ x y, fromMaterial y x → made x < made y) := by
  have h := Lombard.the_order_of_mosess_account_can_follow_material_origin_even_when_material_and_form_are_concreated material formed fromMaterial made told origin asymmetry together sequence
  exact ⟨h.1,h.2.1.1,h.2.2⟩

/-- ST I. 66.1, co. The three missing beauties. -/
theorem lacking_light_exposure_or_vegetation_specifies_three_different_features_without_removing_every_feature_of_heaven_and_earth
    (Kind : Type)
    (sky earth : Kind)
    (lit exposed green covered : Kind → Prop)
    (dark : ¬ lit sky)
    (sea : covered earth)
    (hidden : ∀ x, covered x → ¬ exposed x)
    (barren : ¬ green earth)
    : (¬ lit sky ∧ ¬ exposed earth ∧ ¬ green earth) ∧ (covered earth ∧ ¬ (∀ x, covered x → exposed x)) := by
  have e := hidden _ sea
  exact ⟨⟨dark,e,barren⟩,sea,fun all => e (all _ sea)⟩

/-- ST I. 66.1, ad 1 Two images for one material principle. -/
theorem the_images_of_earth_under_forms_and_water_receiving_shapes_need_not_identify_prime_matter_with_either_element
    (Kind : Type)
    (earth water : Kind)
    (familiar signifies reason : Kind → Kind)
    (elements : familiar earth ≠ familiar water)
    (oneReferent : signifies earth = signifies water)
    (analogies : reason earth ≠ reason water)
    : (signifies earth = signifies water ∧ reason earth ≠ reason water) ∧ ¬ (∀ x, familiar x = signifies x) := by
  exact ⟨⟨oneReferent,analogies⟩,fun all => elements ((all _).trans (oneReferent.trans (all _).symm))⟩

/-- ST I. 66.1, ad 2 The two modes of production. -/
theorem the_earlier_capacity_required_by_natural_change_cannot_be_a_requisite_of_every_production_if_god_creates_without_a_subject
    (Kind : Type)
    (natural creation : Kind)
    (change total : Kind → Prop)
    (priorCapacity : Kind → Kind → Prop)
    (naturalWork : change natural)
    (dependence : ∀ w, change w → (∃ x, priorCapacity w x))
    (firstWork : total creation)
    (independence : ∀ w x, total w → ¬ priorCapacity w x)
    : (∃ x, priorCapacity natural x) ∧ ¬ (∃ x, priorCapacity creation x) ∧ natural ≠ creation := by
  obtain ⟨x,c⟩ := dependence _ naturalWork
  exact ⟨⟨x,c⟩,fun ⟨y,h⟩ => independence _ _ firstWork h,fun e => independence _ _ firstWork (e ▸ c)⟩

/-- ST I. 66.1, ad 3 Why the Eucharistic comparison breaks down. -/
theorem the_sacramental_accident_can_lack_actual_inherence_while_matter_wholly_without_form_lacks_any_ground_of_actuality
    (Kind : Type)
    (accident matter : Kind)
    (apt inheres selfSubsists substance existsActually formed : Kind → Prop)
    (nature : apt accident)
    (sacrament : ¬ inheres accident)
    (kinds : ∀ x, apt x → ¬ selfSubsists x)
    (substanceRule : ∀ x, substance x → selfSubsists x)
    (actual : ∀ x, existsActually x → formed x)
    (bare : ¬ formed matter)
    : (apt accident ∧ ¬ inheres accident ∧ ¬ substance accident) ∧ ¬ existsActually matter := by
  have h := Aquinas.SubstantialBearersAndDimensiveQuantity.preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance accident apt inheres selfSubsists substance nature sacrament kinds substanceRule
  exact ⟨⟨h.1.1,h.1.2,h.2⟩,fun ex => bare (actual _ ex)⟩

/-- ST I. 66.1, ad 4 The answer to the first contrary argument. -/
theorem ordering_a_work_through_an_imperfect_stage_can_manifest_its_makers_intention_without_implying_an_inability_to_complete_it
    (Person Kind : Type)
    (maker : Person)
    (intermediate : Kind)
    (unfinished : Kind → Prop)
    (orders capable : Person → Kind → Prop)
    (stage : unfinished intermediate)
    (plan : orders maker intermediate)
    (power : capable maker intermediate)
    : (unfinished intermediate ∧ orders maker intermediate ∧ capable maker intermediate) ∧ ¬ (∀ a w, orders a w → unfinished w → ¬ capable a w) := by
  exact ⟨⟨stage,plan,power⟩,fun all => all _ _ plan stage power⟩

/-- ST I. 66.1, ad 5 Differences before the days of distinction. -/
theorem the_water_over_the_earth_and_the_dark_region_above_the_water_already_supply_order_before_the_later_work_of_distinction
    (Kind : Type)
    (earth water air : Kind)
    (level : Kind → Nat)
    (first : level earth < level water)
    (second : level water < level air)
    : (level earth < level air ∧ earth ≠ water ∧ water ≠ air) ∧ ¬ (∀ x y, level x = level y) := by
  exact ⟨⟨Nat.lt_trans first second,fun e => (Nat.ne_of_lt first) (congrArg level e),fun e => (Nat.ne_of_lt second) (congrArg level e)⟩,fun all => (Nat.ne_of_lt first) (all _ _)⟩

/-- ST I. 66.1, ad 5 Plato, Maimonides and Moses’s hearers. -/
theorem augustines_report_about_plato_and_maimonidess_dark_fire_place_the_same_element_under_different_words_in_genesis
    (Kind : Type)
    (spirit heaven darkness air fire holySpirit : Kind)
    (platonist guide aquinas : Kind → Kind)
    (common : platonist spirit = air ∧ guide spirit = air)
    (fireNames : platonist heaven = fire ∧ guide darkness = fire)
    (words : heaven ≠ darkness)
    (theological : aquinas spirit = holySpirit)
    (distinct : holySpirit ≠ air)
    : (platonist spirit = guide spirit ∧ platonist heaven = guide darkness ∧ heaven ≠ darkness) ∧ aquinas spirit ≠ guide spirit := by
  exact ⟨⟨common.1.trans common.2.symm,fireNames.1.trans fireNames.2.symm,words⟩,fun e => distinct (theological.symm.trans (e.trans common.2))⟩

end Aquinas.Prima
