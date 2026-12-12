import Scholasticism.Lombard.RibAndImmortalityArguments
import Scholasticism.Aquinas.TheEndsOfGenerationAndTheTwoSensesOfSubjection

namespace Aquinas.Prima

/-- ST I. 92.2, arg. 1 The analogy from other animals. -/
theorem a_feature_common_to_animals_does_not_make_every_other_ground_for_their_manner_of_origin_common
    (Species : Type)
    (human beast : Species)
    (sexual sharedHousehold : Species → Prop)
    (feature : sexual human ∧ sexual beast)
    (difference : sharedHousehold human ∧ ¬ sharedHousehold beast)
    : human ≠ beast ∧ ¬ (∀ x y, sexual x → sexual y → (sharedHousehold x ↔ sharedHousehold y)) := by
  exact ⟨fun eq => difference.2 (eq ▸ difference.1),fun rule => difference.2 ((rule _ _ feature.1 feature.2).mp difference.1)⟩

/-- ST I. 92.2, arg. 2 One species and its immediate material. -/
theorem two_members_of_one_species_can_have_different_immediate_material_sources_even_when_the_same_general_kind_of_matter_enters_both
    (Person Matter ClassTag : Type)
    (adam eve : Person)
    (clay rib : Matter)
    (material : Person → Matter)
    (sort : Matter → ClassTag)
    (earth : material adam = clay)
    (side : material eve = rib)
    (different : clay ≠ rib)
    (sameSort : sort clay = sort rib)
    : sort (material adam) = sort (material eve) ∧ material adam ≠ material eve := by
  constructor
  · simpa only [earth,side] using sameSort
  · exact fun eq => different (earth.symm.trans (eq.trans side))

/-- ST I. 92.2, arg. 3 The scope of the kinship prohibition. -/
theorem the_levitical_rule_forbidding_a_close_relative_needs_a_premise_identifying_the_relationship_as_one_of_the_forbidden_kinds
    (Pair : Type)
    (family firstPair : Pair)
    (bodilyOrigin prohibited : Pair → Prop)
    (kin : bodilyOrigin family ∧ prohibited family)
    (first : bodilyOrigin firstPair ∧ ¬ prohibited firstPair)
    : (∃ p, bodilyOrigin p ∧ prohibited p) ∧ ¬ (∀ p, bodilyOrigin p → prohibited p) := by
  exact ⟨⟨family,kin⟩,fun all => first.2 (all _ first.1)⟩

/-- ST I. 92.2, s. c. The additional clause in the Latin Sirach. -/
theorem the_vulgate_description_of_the_helper_and_her_source_is_directional
    (Person : Type)
    (adam eve : Person)
    (takenFrom helps : Person → Person → Prop)
    (verse : takenFrom eve adam ∧ helps eve adam)
    (asymmetry : ∀ x y, takenFrom x y → ¬ takenFrom y x)
    : (helps eve adam ∧ ¬ takenFrom adam eve) ∧ eve ≠ adam := by
  have reverse := asymmetry _ _ verse.1
  exact ⟨⟨verse.2,reverse⟩,fun eq => reverse (eq ▸ verse.1)⟩

/-- ST I. 92.2, co. The first reason and its limit. -/
theorem the_single_human_root_of_the_lineage_in_acts_is_himself_a_recipient_of_divine_creation
    (Person : Type)
    (god adam eve : Person)
    (human : Person → Prop)
    (lineage creates : Person → Person → Prop)
    (first : human adam)
    (self : lineage adam adam)
    (rib : lineage eve adam)
    (posterity : ∀ p, human p → p = adam ∨ p = eve ∨ lineage p adam ∨ lineage p eve)
    (through : ∀ p q r, lineage p q → lineage q r → lineage p r)
    (noPrior : ∀ p, lineage adam p → p = adam)
    (maker : creates god adam)
    (noSelf : ¬ creates adam adam)
    : ((∀ p, human p → lineage p adam) ∧ (∀ p, (∀ x, human x → lineage x p) → p = adam)) ∧ god ≠ adam := by
  have root := Lombard.the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis adam eve human lineage first self rib posterity through noPrior
  exact ⟨root,fun eq => noSelf (eq ▸ maker)⟩

/-- ST I. 92.2, co. The second reason and its object. -/
theorem a_recognized_bond_of_origin_can_ground_attachment_to_a_spouse_without_identifying_marriage_with_all_kinship
    (Bond : Type)
    (spousal neighbour : Bond)
    (recognized attached lasting owesLove married : Bond → Prop)
    (origin : recognized spousal)
    (closeness : ∀ p, recognized p → attached p)
    (fidelity : ∀ p, attached p → lasting p)
    (duties : owesLove spousal ∧ owesLove neighbour)
    (status : married spousal ∧ ¬ married neighbour)
    : (lasting spousal ∧ married spousal) ∧ (owesLove neighbour ∧ ¬ married neighbour) ∧ ¬ (∀ p, owesLove p → married p) := by
  have lasts := origin_from_a_spouse_as_a_sign_of_enduring_union Bond spousal recognized attached lasting origin closeness fidelity
  exact ⟨⟨lasts,status.1⟩,⟨duties.2,status.2⟩,fun law => status.2 (law _ duties.2)⟩

/-- ST I. 92.2, co. The third reason in Aristotle and Aquinas. -/
theorem contributing_to_a_common_household_end_can_extend_the_partnership_beyond_a_reproductive_act
    (Action End : Type)
    (firstWork secondWork generation : Action)
    (household : End)
    (serves : Action → End → Prop)
    (uses : serves firstWork household ∧ serves secondWork household)
    (varied : firstWork ≠ secondWork)
    (extra : secondWork ≠ generation)
    : (∃ x y, x ≠ y ∧ serves x household ∧ serves y household) ∧ ¬ (∀ x, serves x household → x = generation) := by
  exact ⟨⟨firstWork,secondWork,varied,uses⟩,fun every => extra (every _ uses.2)⟩

/-- ST I. 92.2, co. The fourth reason in Ephesians. -/
theorem the_relation_of_the_church_to_christ_interprets_the_direction_of_the_genesis_figure_without_identifying_its_bearers
    (Figure Referent : Type)
    (adam eve : Figure)
    (christ church : Referent)
    (signifies : Figure → Referent)
    (husband : signifies adam = christ)
    (wife : signifies eve = church)
    (distinct : christ ≠ church)
    : (signifies eve = church ∧ signifies adam = christ) ∧ ¬ (signifies eve = christ ∧ signifies adam = church) ∧ eve ≠ adam := by
  exact ⟨⟨wife,husband⟩,fun rev => distinct (rev.1.symm.trans wife),fun eq => distinct (husband.symm.trans ((congrArg signifies eq).symm.trans wife))⟩

/-- ST I. 92.2, ad 1 A reply by reference to the four reasons. -/
theorem a_reason_specific_to_the_foundation_of_the_human_household_blocks_the_inference_from_other_sexed_animals
    (Action End : Type)
    (task1 task2 generation : Action)
    (home : End)
    (serves : Action → End → Prop)
    (bothSexed : Prop)
    (common : bothSexed)
    (works : serves task1 home ∧ serves task2 home)
    (diverse : task1 ≠ task2)
    (additional : task2 ≠ generation)
    : bothSexed ∧ ¬ (∀ a, serves a home → a = generation) := by
  have extra := contributing_to_a_common_household_end_can_extend_the_partnership_beyond_a_reproductive_act Action End task1 task2 generation home serves works diverse additional
  exact ⟨common,extra.2⟩

/-- ST I. 92.2, ad 2 The domain of the material restriction. -/
theorem a_rule_limiting_the_matter_of_natural_generation_does_not_limit_all_divine_formation_within_a_species
    (Person Matter : Type)
    (adam eve : Person)
    (clay rib seed : Matter)
    (material : Person → Matter)
    (ordinary human : Person → Prop)
    (formed : human adam ∧ human eve)
    (first : material adam = clay)
    (second : material eve = rib)
    (separate : clay ≠ rib)
    (natural : ∀ p, ordinary p → material p = seed)
    : (∀ p q, ordinary p → ordinary q → material p = material q) ∧ ¬ (∀ p q, human p → human q → material p = material q) := by
  exact ⟨fun p q hp hq => (natural _ hp).trans (natural _ hq).symm,fun all => separate (first.symm.trans ((all _ _ formed.1 formed.2).trans second))⟩

/-- ST I. 92.2, ad 3 Why Eve is not called Adam’s daughter. -/
theorem derivation_of_the_first_womans_body_from_the_man_does_not_give_the_filiation_presupposed_by_the_objection
    (Person : Type)
    (adam eve : Person)
    (takenFrom naturallyBegotten daughter : Person → Person → Prop)
    (formation : takenFrom eve adam)
    (extraordinary : ¬ naturallyBegotten eve adam)
    (filiation : ∀ x y, daughter x y → naturallyBegotten x y)
    : (takenFrom eve adam ∧ ¬ daughter eve adam) ∧ ¬ (∀ x y, takenFrom x y → daughter x y) := by
  have no := fun d => extraordinary (filiation _ _ d)
  exact ⟨⟨formation,no⟩,fun each => no (each _ _ formation)⟩

end Aquinas.Prima
