import Scholasticism.Aquinas.TheInnerPersonTheCompositeAndTheDefinitionOfHumanity
import Scholasticism.Lombard.ImageSoulAndParadiseArguments

namespace Aquinas.Prima

/-- ST I. 75.5, arg. 1 The analogy between first act and first potency. -/
theorem the_inference_from_an_intellectual_capacity_to_prime_matter_requires_a_common_material_recipient_for_every_potency
    (Kind : Type)
    (soul matter : Kind)
    (potential : Kind → Prop)
    (shares constituent : Kind → Kind → Prop)
    (capable : potential soul)
    (uniform : ∀ x, potential x → shares x matter)
    (constitutive : ∀ x, shares x matter → constituent matter x)
    : shares soul matter ∧ constituent matter soul := by
  have h := uniform _ capable
  exact ⟨h,constitutive _ h⟩

/-- ST I. 75.5, arg. 2 A subject for learning and virtue. -/
theorem a_change_from_ignorance_to_knowledge_implies_material_constitution_only_if_both_underlying_and_changing_are_marks_exclusive_to_matter
    (Kind : Type)
    (soul : Kind)
    (learns subject changes material : Kind → Prop)
    (acquired : learns soul)
    (alteration : ∀ x, learns x → subject x ∧ changes x)
    (exclusive : ∀ x, subject x → changes x → material x)
    : (subject soul ∧ changes soul) ∧ material soul := by
  have h := alteration _ acquired
  exact ⟨h,exclusive _ h.1 h.2⟩

/-- ST I. 75.5, arg. 3 Whether immaterial things have a cause. -/
theorem existence_from_a_creator_implies_matter_if_every_immaterial_thing_is_uncaused_in_absolutely_every_respect
    (Kind : Type)
    (soul : Kind)
    (created caused material : Kind → Prop)
    (creature : created soul)
    (source : ∀ x, created x → caused x)
    (reading : ∀ x, ¬ material x → ¬ caused x)
    : caused soul ∧ material soul := by
  classical
  refine ⟨source _ creature,?_⟩
  by_contra h
  exact reading _ h (source _ creature)

/-- ST I. 75.5, arg. 4 An immaterial form and infinite actuality. -/
theorem reserving_pure_act_to_god_would_imply_matter_in_a_created_soul_if_every_immaterial_form_were_pure_act
    (Kind : Type)
    (god soul : Kind)
    (material pure : Kind → Prop)
    (distinct : soul ≠ god)
    (absolute : ∀ x, pure x → x = god)
    (rule : ∀ x, ¬ material x → pure x)
    : ¬ pure soul ∧ material soul := by
  classical
  have n := fun h => distinct (absolute _ h)
  refine ⟨n,?_⟩
  by_contra h
  exact n (rule _ h)

/-- ST I. 75.5, s. c. Augustine’s conclusion and his conditional proposal. -/
theorem excluding_a_body_and_an_irrational_soul_as_preexisting_material_sources_does_not_exclude_a_formable_principle_prior_only_in_origin
    (Kind : Type)
    (body bruteSoul formable : Kind)
    (priorInTime priorInOrigin proposedSource : Kind → Prop)
    (temporal : priorInTime body ∧ priorInTime bruteSoul)
    (excluded : ∀ x, priorInTime x → ¬ proposedSource x)
    (possibleCase : proposedSource formable ∧ priorInOrigin formable)
    : (¬ proposedSource body ∧ ¬ proposedSource bruteSoul) ∧ (priorInOrigin formable ∧ ¬ priorInTime formable) ∧ ¬ (∀ x, proposedSource x → priorInTime x) := by
  have n := fun h => excluded _ h possibleCase.1
  exact ⟨⟨excluded _ temporal.1,excluded _ temporal.2⟩,⟨possibleCase.2,n⟩,fun all => n (all _ possibleCase.1)⟩

/-- ST I. 75.5, co. The soul considered as a form of a body. -/
theorem if_a_composite_animates_only_through_one_constituent_then_that_constituent_is_the_first_principle_of_animation
    (Kind : Type)
    (compound part : Kind)
    (first : Kind → Prop)
    (proper : part ≠ compound)
    (constituent : first part)
    (unique : ∀ x y, first x → first y → x = y)
    : ¬ first compound ∧ (∃ x, first x ∧ x ≠ compound) := by
  exact ⟨fun h => proper (unique _ _ constituent h),⟨part,constituent,proper⟩⟩

/-- ST I. 75.5, co. The intellectual consideration of stone. -/
theorem grasping_stone_as_stone_tests_the_mode_of_reception_of_its_form_in_the_human_intellect
    (Person Kind : Type)
    (intellect : Person)
    (stone : Kind)
    (universal individual : Person → Kind → Prop)
    (intrinsicMatter : Person → Prop)
    (known : universal intellect stone)
    (modes : ∀ x f, universal x f → ¬ individual x f)
    (receiver : ∀ x f, intrinsicMatter x → universal x f → individual x f)
    : (universal intellect stone ∧ ¬ individual intellect stone) ∧ ¬ intrinsicMatter intellect := by
  exact the_universal_object_of_an_intellectual_act_excludes_material_reception_under_the_rule_about_individuation Person Kind intellect stone universal individual intrinsicMatter known modes receiver

/-- ST I. 75.5, ad 1 The asymmetry of giving and receiving. -/
theorem one_active_source_of_distinct_acts_does_not_require_one_receptive_subject_adequate_to_every_act
    (Person Kind : Type)
    (matter intellect : Person)
    (oneForm universalForm : Kind)
    (gives : Kind → Prop)
    (receives : Person → Kind → Prop)
    (source : gives oneForm ∧ gives universalForm)
    (matterMode : receives matter oneForm ∧ ¬ receives matter universalForm)
    (mindMode : receives intellect universalForm ∧ ¬ receives intellect oneForm)
    (options : ∀ x, x = matter ∨ x = intellect)
    : (matter ≠ intellect ∧ gives oneForm ∧ gives universalForm) ∧ ¬ (∃ x, receives x oneForm ∧ receives x universalForm) := by
  refine ⟨⟨fun e => mindMode.2 (e ▸ matterMode.1),source⟩,?_⟩
  rintro ⟨x,h,k⟩
  rcases options x with rfl | rfl
  · exact matterMode.2 k
  · exact mindMode.2 h

/-- ST I. 75.5, ad 2 The subject of a cognitive change. -/
theorem learning_changes_the_actual_knowledge_of_a_subject_without_changing_the_individual_that_knows
    (Person Kind : Type)
    (before after : Kind)
    (knower : Kind → Person)
    (knows : Kind → Prop)
    (subject : knower before = knower after)
    (learning : ¬ knows before ∧ knows after)
    : (before ≠ after ∧ knower before = knower after) ∧ ¬ (∀ x y, ¬ knows x → knows y → knower x ≠ knower y) := by
  exact ⟨⟨fun e => learning.1 (e ▸ learning.2),subject⟩,fun all => all _ _ learning.1 learning.2 subject⟩

/-- ST I. 75.5, ad 3 The scope of Aristotle’s cause. -/
theorem a_form_created_without_an_underlying_subject_has_a_cause_of_existence_without_a_cause_transmuting_matter_to_its_form
    (Kind : Type)
    (soul : Kind)
    (created givenBeing transformed subjectOfChange : Kind → Prop)
    (origin : created soul)
    (gift : ∀ x, created x → givenBeing x)
    (immediate : ¬ subjectOfChange soul)
    (transmutation : ∀ x, transformed x → subjectOfChange x)
    : (givenBeing soul ∧ ¬ transformed soul) ∧ ¬ (∀ x, givenBeing x → transformed x) := by
  have n := fun h => immediate (transmutation _ h)
  exact ⟨⟨gift _ origin,n⟩,fun all => n (all _ (gift _ origin))⟩

/-- ST I. 75.5, ad 4 Form and participated existence. -/
theorem a_created_immaterial_soul_can_receive_being_without_being_pure_act_or_identical_to_god
    (Kind : Type)
    (soul god : Kind)
    (essence existence : Kind → Kind)
    (immaterial receives pure receptive potential : Kind → Prop)
    (creature : immaterial soul ∧ essence soul ≠ existence soul)
    (possible : essence god ≠ existence god → receptive (essence god))
    (potency : ∀ e, receptive e → potential e)
    (divine : ¬ potential (essence god))
    (gift : ∀ x, essence x ≠ existence x → receives x)
    (unmixed : ∀ x, pure x → ¬ receives x)
    : (immaterial soul ∧ receives soul ∧ ¬ pure soul) ∧ soul ≠ god := by
  have h := a_subsistent_form_can_be_immaterial_yet_receptive_with_respect_to_its_own_act_of_being Kind soul god essence existence immaterial receives pure receptive potential creature possible potency divine gift unmixed
  exact ⟨⟨h.1.1,h.1.2,h.2.1⟩,h.2.2⟩

/-- ST I. 75.5, s. c. Voice and song in Augustine and Lombard. -/
theorem the_priority_of_voice_in_a_sung_phrase_does_not_place_an_unformed_voice_before_the_song_in_time
    (Kind : Type)
    (voice song : Kind)
    (fromVoice : Kind → Kind → Prop)
    (sounds : Kind → Nat)
    (formation : fromVoice song voice)
    (direction : ¬ fromVoice voice song)
    (together : sounds voice = sounds song)
    : (voice ≠ song ∧ sounds voice = sounds song) ∧ ¬ (∀ x y, fromVoice y x → sounds x < sounds y) := by
  exact Lombard.origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing voice song fromVoice sounds formation direction together

/-- ST I. 75.5, s. c. The full force of the scholastic negative. -/
theorem the_two_exclusions_in_the_scholastic_formulation_jointly_distinguish_the_souls_creation_from_the_bodys_formation_out_of_clay
    (Person Kind : Type)
    (god : Person)
    (earth divineSubstance body soul : Kind)
    (makes : Person → Kind → Prop)
    (material : Kind → Kind → Prop)
    (corporeal spiritual exNihilo : Kind → Prop)
    (bodyMade : makes god body)
    (soulMade : makes god soul)
    (clay : material body earth)
    (kinds : ∀ m, corporeal m ∨ spiritual m)
    (noBody : ∀ m, corporeal m → ¬ material soul m)
    (noSpirit : ∀ m, spiritual m → ¬ material soul m)
    (sense : ∀ x, exNihilo x ↔ (makes god x ∧ ¬ (∃ m, material x m)))
    : (makes god body ∧ makes god soul) ∧ (¬ exNihilo body ∧ exNihilo soul) ∧ ¬ material soul divineSubstance := by
  have h := Lombard.the_two_works_of_one_creator_in_genesis_differ_in_whether_a_material_source_can_be_assigned god earth divineSubstance body soul makes material corporeal spiritual exNihilo bodyMade soulMade clay kinds noBody noSpirit sense
  exact ⟨h.1,h.2.1,h.2.2.1.2⟩

end Aquinas.Prima
