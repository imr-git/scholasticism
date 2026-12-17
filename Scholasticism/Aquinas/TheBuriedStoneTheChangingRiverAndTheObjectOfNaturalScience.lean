import Scholasticism.Aquinas.OneRationalWillForAnEndAndForTheMeansOfAttainingIt

namespace Aquinas.Prima

/-- ST I. 84.1, arg. 1 What the dialogue provisionally accepts. -/
theorem augustines_unseen_stone_tests_the_claim_that_a_real_body_must_appear_to_a_bodily_sense
    (Object Person : Type)
    (stone : Object)
    (genuine : Object → Prop)
    (sees couldSee : Person → Object → Prop)
    (buried : genuine stone ∧ (∀ p, ¬ sees p stone))
    : (∃ x, genuine x ∧ (∀ p, ¬ sees p x)) ∧ ¬ (∀ x, genuine x → (∃ p, sees p x)) := by
  have h := a_genuine_buried_stone_refutes_actual_observation_as_a_condition_of_genuineness Object Person stone genuine sees couldSee buried
  exact ⟨⟨stone,buried⟩,h.1⟩

/-- ST I. 84.1, arg. 1 Augustine’s three sights. -/
theorem distinguishing_the_act_of_grasping_love_from_picturing_ones_neighbour_does_not_restrict_every_intelligible_object_to_a_picture
    (Object : Type)
    (letters neighbour love : Object)
    (visible pictured understood : Object → Prop)
    (reading : visible letters)
    (absent : ¬ visible neighbour ∧ pictured neighbour)
    (charity : understood love ∧ ¬ pictured love)
    : (letters ≠ neighbour ∧ neighbour ≠ love) ∧ (∃ x, understood x ∧ ¬ pictured x) ∧ ¬ (∀ x, pictured x → visible x) := by
  have h := the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention Object letters neighbour love visible pictured understood reading absent charity
  exact ⟨h.1,⟨love,charity⟩,h.2.2⟩

/-- ST I. 84.1, arg. 2 The proposed symmetry of cognitive powers. -/
theorem failure_of_sense_to_reach_a_spiritual_object_does_not_make_the_scope_of_intellect_symmetrically_exclusive
    (Object : Type)
    (body good : Object)
    (senses understands : Object → Prop)
    (bodyPerceived : senses body)
    (inclusion : ∀ x, senses x → understands x)
    (higher : understands good ∧ ¬ senses good)
    : (senses body ∧ understands body) ∧ ¬ (∀ x, understands x → senses x) ∧ ¬ (∀ x, senses x → ¬ understands x) := by
  have h := inclusion _ bodyPerceived
  exact ⟨⟨bodyPerceived,h⟩,fun all => higher.2 (all _ higher.1),fun all => all _ bodyPerceived h⟩

/-- ST I. 84.1, arg. 3 What changes in a moving body. -/
theorem variation_in_the_position_of_a_body_does_not_entail_variation_in_every_predicate_under_which_it_is_known
    (Time Place Classification : Type)
    (early late : Time)
    (position : Time → Place)
    (kindOf : Time → Classification)
    (motion : position early ≠ position late)
    (persistence : kindOf early = kindOf late)
    : early ≠ late ∧ ¬ (∀ x y, position x ≠ position y → kindOf x ≠ kindOf y) := by
  exact ⟨fun e => motion (congrArg position e),fun all => all _ _ motion persistence⟩

/-- ST I. 84.1, s. c. The object of natural science. -/
theorem the_existence_of_natural_science_entails_that_at_least_one_intellectual_act_reaches_a_movable_body
    (Body : Type)
    (specimen : Body)
    (mobile knownByScience knownIntellectually : Body → Prop)
    (physics : mobile specimen ∧ knownByScience specimen)
    (science : ∀ x, knownByScience x → knownIntellectually x)
    : (∃ x, mobile x ∧ knownIntellectually x) ∧ ¬ (∀ x, mobile x → ¬ knownIntellectually x) := by
  have h := science _ physics.2
  exact ⟨⟨specimen,physics.1,h⟩,fun all => all _ physics.1 h⟩

/-- ST I. 84.1, co. Heraclitus and the river. -/
theorem successive_contacts_can_involve_different_water_while_remaining_contacts_with_one_river
    (Contact Water River : Type)
    (earlier later : Contact)
    (portion : Contact → Water)
    (channel : Contact → River)
    (change : portion earlier ≠ portion later)
    (course : channel earlier = channel later)
    : (earlier ≠ later ∧ channel earlier = channel later) ∧ ¬ (∀ x y, channel x = channel y → portion x = portion y) := by
  exact ⟨⟨fun e => change (congrArg portion e),course⟩,fun all => change (all _ _ course)⟩

/-- ST I. 84.1, co. The first difficulty for a science of separated forms. -/
theorem a_science_confined_to_separate_unchanging_forms_would_omit_the_material_and_moving_causes_of_a_physical_change
    (Cause : Type)
    (bronze maker : Cause)
    (material moving separate known : Cause → Prop)
    (examples : material bronze ∧ moving maker)
    (physics : known bronze ∧ known maker)
    (separation : ∀ x, separate x → ¬ material x ∧ ¬ moving x)
    : (known bronze ∧ ¬ separate bronze) ∧ (known maker ∧ ¬ separate maker) ∧ ¬ (∀ x, known x → separate x) := by
  have a := fun h => (separation bronze h).1 examples.1
  have c := fun h => (separation maker h).2 examples.2
  exact ⟨⟨physics.1,a⟩,⟨physics.2,c⟩,fun all => a (all _ physics.1)⟩

/-- ST I. 84.1, co. The second difficulty concerns explanation. -/
theorem unchanged_information_about_a_separate_form_cannot_determine_a_difference_between_two_sensible_states_without_an_additional_connection
    (World Form Fact : Type)
    (here elsewhere : World)
    (information : World → Form)
    (physical : World → Fact)
    (sameForm : information here = information elsewhere)
    (difference : physical here ≠ physical elsewhere)
    : ¬ (∃ explain : Form → Fact, ∀ x, explain (information x) = physical x) := by
  rintro ⟨explain,rule⟩
  exact difference ((rule here).symm.trans ((congrArg explain sameForm).trans (rule elsewhere)))

/-- ST I. 84.1, co. A sensible form in different subjects. -/
theorem the_same_coloured_appearance_can_be_received_without_the_gold_and_whiteness_without_the_sweetness
    (Subject : Type)
    (sweetWhite plainWhite gold eye : Subject)
    (white sweet goldenColour goldMatter : Subject → Prop)
    (whites : white sweetWhite ∧ white plainWhite)
    (tastes : sweet sweetWhite ∧ ¬ sweet plainWhite)
    (colour : goldenColour gold ∧ goldenColour eye)
    (matter : goldMatter gold ∧ ¬ goldMatter eye)
    : (sweetWhite ≠ plainWhite ∧ ¬ (∀ x, white x → sweet x)) ∧ (gold ≠ eye ∧ ¬ (∀ x, goldenColour x → goldMatter x)) := by
  exact ⟨⟨fun e => tastes.2 (e ▸ tastes.1),fun all => tastes.2 (all _ whites.2)⟩,⟨fun e => matter.2 (e ▸ matter.1),fun all => matter.2 (all _ colour.2)⟩⟩

/-- ST I. 84.1, co. The mode follows the recipient. -/
theorem a_bodily_thing_known_and_an_immaterial_mode_of_reception_can_be_affirmed_together
    (Subject Form : Type)
    (body mind : Subject)
    (likeness : Form)
    (bodily immaterial : Subject → Prop)
    (receives intellectualReception : Subject → Form → Prop)
    (knownThrough : Subject → Form → Prop)
    (objectCase : bodily body ∧ knownThrough body likeness)
    (reception : receives mind likeness)
    (intellectual : immaterial mind)
    (recipient : ∀ r f, immaterial r → receives r f → intellectualReception r f)
    : (bodily body ∧ knownThrough body likeness ∧ intellectualReception mind likeness) ∧ ¬ (∀ x f, bodily x → knownThrough x f → ¬ intellectualReception mind f) := by
  have h := the_mode_of_a_known_form_follows_its_recipient Subject Form body mind likeness bodily immaterial receives intellectualReception objectCase.1 reception intellectual recipient
  exact ⟨⟨h.1,objectCase.2,h.2⟩,fun all => all _ _ h.1 objectCase.2 h.2⟩

/-- ST I. 84.1, ad 1 That through which and that which. -/
theorem the_immaterial_form_present_to_the_intellect_can_be_the_means_for_knowing_a_body_that_is_not_itself_in_the_intellect
    (Object : Type)
    (body species : Object)
    (presentInMind known : Object → Prop)
    (representedBy : Object → Object → Prop)
    (relation : representedBy body species)
    (inner : presentInMind species ∧ ¬ presentInMind body)
    (cognition : ∀ x f, representedBy x f → presentInMind f → known x)
    : (known body ∧ body ≠ species) ∧ ¬ (∀ x, known x → presentInMind x) := by
  have k := cognition _ _ relation inner.1
  exact ⟨⟨k,fun e => inner.2 (e.symm ▸ inner.1)⟩,fun all => inner.2 (all _ k)⟩

/-- ST I. 84.1, ad 2 Augustine on Elisha’s knowledge. -/
theorem god_and_the_prophet_in_augustines_examples_refute_the_claim_that_every_known_bodily_event_must_be_seen_by_the_knowers_eyes
    (Knower Event : Type)
    (god prophet : Knower)
    (gift : Event)
    (physical : Event → Prop)
    (knows seesWithEyes : Knower → Event → Prop)
    (event : physical gift)
    (divine : knows god gift ∧ ¬ seesWithEyes god gift)
    (narrative : knows prophet gift ∧ ¬ seesWithEyes prophet gift)
    : (∃ p, knows p gift ∧ ¬ seesWithEyes p gift) ∧ ¬ (∀ p e, physical e → knows p e → seesWithEyes p e) ∧ knows god gift := by
  exact ⟨⟨prophet,narrative⟩,fun all => narrative.2 (all _ _ event narrative.1),divine.1⟩

/-- ST I. 84.1, ad 3 Two kinds of persistence through change. -/
theorem a_change_of_quality_can_preserve_the_substance_and_a_change_of_substantial_form_can_preserve_its_material_subject
    (Case : Type)
    (alteration generation : Case)
    (changedQuality changedForm sameSubstance sameMatter : Case → Prop)
    (firstChange : changedQuality alteration ∧ sameSubstance alteration)
    (secondChange : changedForm generation ∧ sameMatter generation)
    (destructive : ∀ x, changedForm x → ¬ sameSubstance x)
    : (sameSubstance alteration ∧ ¬ sameSubstance generation) ∧ (changedForm generation ∧ sameMatter generation) ∧ alteration ≠ generation := by
  have n := destructive _ secondChange.1
  exact ⟨⟨firstChange.2,n⟩,secondChange,fun e => n (e ▸ firstChange.2)⟩

/-- ST I. 84.1, ad 3 An invariant implication about Socrates. -/
theorem socrates_can_cease_to_sit_while_the_entailment_from_sitting_to_remaining_in_place_holds_at_every_time
    (Moment : Type)
    (seated risen : Moment)
    (sits staysAtPlace : Moment → Prop)
    (nowSeated : sits seated)
    (later : ¬ sits risen)
    (connection : ∀ t, sits t → staysAtPlace t)
    : (staysAtPlace seated ∧ ¬ (∀ t, sits t)) ∧ (∀ t, sits t → staysAtPlace t) ∧ seated ≠ risen := by
  have h := a_contingent_run_can_have_a_necessary_consequence Moment sits staysAtPlace seated risen nowSeated later connection
  exact ⟨h,connection,fun e => later (e ▸ nowSeated)⟩

end Aquinas.Prima
