import Scholasticism.Lombard.AngelicGraceAndPowerArguments
import Scholasticism.Aquinas.LearningFromImagesAndIlluminatingAnotherMind

namespace Aquinas.Prima

/-- ST I. 54.5, arg. 1 The account of life ascribed to the Platonists. -/
theorem augustines_ascription_of_sensing_to_angelic_life_requires_a_literal_organic_reading_to_yield_a_sense_faculty
    (Kind : Type)
    (angel : Kind)
    (senses understands needsNutrition hasSensitivePower : Kind → Prop)
    (description : senses angel ∧ understands angel ∧ ¬ needsNutrition angel)
    (literal : ∀ x, senses x → hasSensitivePower x)
    : (hasSensitivePower angel ∧ understands angel) ∧ ¬ (∀ x, senses x → needsNutrition x) := by
  exact ⟨⟨literal _ description.1,description.2.1⟩,fun all => description.2.2 (all _ description.1)⟩

/-- ST I. 54.5, arg. 2 From accumulated memories to experience. -/
theorem to_infer_a_sensory_memory_from_knowledge_by_experience_one_must_apply_the_human_history_of_experience_to_the_spirit
    (Person Kind : Type)
    (fallen : Person)
    (event : Kind)
    (experienced knows : Person → Kind → Prop)
    (goodWill sensoryMemory : Person → Prop)
    (occasion : experienced fallen event)
    (learning : ∀ s f, experienced s f → knows s f)
    (corruption : ¬ goodWill fallen)
    (transfer : ∀ s f, experienced s f → sensoryMemory s)
    : (knows fallen event ∧ sensoryMemory fallen) ∧ ¬ (∀ s, knows s event → goodWill s) := by
  have k := Lombard.empirical_knowledge_can_survive_the_loss_of_a_good_will fallen event experienced knows goodWill occasion learning corruption
  exact ⟨⟨k.1,transfer _ _ occasion⟩,k.2⟩

/-- ST I. 54.5, arg. 3 Whose imagination is at issue. -/
theorem transferring_demonic_fancy_to_a_good_angel_requires_both_a_literal_reading_of_fancy_and_a_natural_faculty
    (Kind : Type)
    (demon angel : Kind)
    (hasFancy hasImagination : Kind → Prop)
    (nature : Kind → Nat)
    (textual : hasFancy demon)
    (literal : ∀ x, hasFancy x → hasImagination x)
    (natural : ∀ x y, nature x = nature y → hasImagination x → hasImagination y)
    (common : nature demon = nature angel)
    (good : ¬ hasFancy angel)
    : (hasImagination demon ∧ hasImagination angel) ∧ ¬ (∀ x, hasImagination x → hasFancy x) := by
  have d := literal _ textual
  have h := natural _ _ common d
  exact ⟨⟨d,h⟩,fun all => good (all _ h)⟩

/-- ST I. 54.5, s. c. The whole sequence in Gregory’s Ascension homily. -/
theorem gregorys_comparison_in_mark_allows_the_angel_to_be_included_among_those_said_to_sense
    (Kind : Type)
    (human beast angel : Kind)
    (senses discerns : Kind → Prop)
    (comparison : senses human ∧ senses beast ∧ discerns human ∧ discerns angel)
    (surrounding : senses angel ∧ ¬ discerns beast)
    : (senses angel ∧ discerns angel) ∧ ¬ (∀ x, discerns x → ¬ senses x) ∧ beast ≠ angel := by
  exact ⟨⟨surrounding.1,comparison.2.2.2⟩,fun all => all _ comparison.2.2.2 surrounding.1,fun e => surrounding.2 (e ▸ comparison.2.2.2)⟩

/-- ST I. 54.5, s. c. Why every creature can designate the human hearer. -/
theorem sharing_some_attribute_with_each_kind_of_creature_does_not_require_human_identity_with_each_kind
    (Person Kind : Type)
    (human stone : Person)
    (considered : Person → Prop)
    (aspect : Person → Kind)
    (has : Person → Kind → Prop)
    (classes : considered stone)
    (rock : human ≠ stone)
    (shared : ∀ x, considered x → has human (aspect x) ∧ has x (aspect x))
    : (∀ x, considered x → (∃ f, has human f ∧ has x f)) ∧ ¬ (∀ x, considered x → human = x) := by
  exact ⟨fun x h => ⟨aspect x,shared _ h⟩,fun all => rock (all _ classes)⟩

/-- ST I. 54.5, co. The eye, the ear and the bearer of a faculty. -/
theorem the_absence_of_a_naturally_united_body_rules_out_sight_and_hearing_whose_organs_would_belong_to_that_body
    (Person Kind : Type)
    (angel : Person)
    (eyeSight hearing : Kind)
    (intellectual incorporealWhole naturalBody : Person → Prop)
    (sensory : Kind → Prop)
    (belongsTo organIn : Kind → Person → Prop)
    (order : intellectual angel)
    (testimony : ∀ x, intellectual x → incorporealWhole x)
    (composition : ∀ x, naturalBody x → ¬ incorporealWhole x)
    (bodily : ∀ f x, organIn f x → naturalBody x)
    (instrument : ∀ f x, sensory f → belongsTo f x → organIn f x)
    (senses : sensory eyeSight ∧ sensory hearing)
    : (¬ belongsTo eyeSight angel ∧ ¬ belongsTo hearing angel) ∧ (∀ f, sensory f → ¬ belongsTo f angel) := by
  have n := (dionysiuss_predication_of_incorporeality_supports_the_denial_of_a_natural_body_when_it_applies_to_the_whole_angel Person angel intellectual incorporealWhole naturalBody order testimony composition).2
  have h := no_angelic_sensory_power_operating_through_an_organ Person Kind angel sensory belongsTo organIn instrument (fun f o => n (bodily f _ o))
  exact ⟨⟨h _ senses.1,h _ senses.2⟩,h⟩

/-- ST I. 54.5, co. What remains after the exclusion. -/
theorem the_exclusion_of_all_organ_bound_powers_leaves_intellect_and_will_under_the_stated_classification_of_faculties
    (Kind : Type)
    (intellect will : Kind)
    (belongs organic cognitive : Kind → Prop)
    (classification : ∀ f, belongs f → f = intellect ∨ f = will ∨ organic f)
    (separation : ∀ f, belongs f → ¬ organic f)
    (apprehends : cognitive intellect)
    (appetite : ¬ cognitive will)
    : (∀ f, belongs f → f = intellect ∨ f = will) ∧ (∀ f, belongs f → cognitive f → f = intellect) ∧ intellect ≠ will := by
  have h : ∀ f, belongs f → f = intellect ∨ f = will := by
    intro f i
    rcases classification _ i with a | w | o
    · exact Or.inl a
    · exact Or.inr w
    · exact (separation _ i o).elim
  refine ⟨h,?_,fun e => appetite (e ▸ apprehends)⟩
  intro f i c
  rcases h _ i with a | w
  · exact a
  · exact (appetite (w ▸ c)).elim

/-- ST I. 54.5, ad 1 The first of the two replies to the authorities. -/
theorem augustines_two_accounts_of_spiritual_punishment_retain_the_same_claim_about_pain_under_opposite_bodily_hypotheses
    (Kind : Type)
    (aerialCase incorporealCase : Kind)
    (hasAirBody contactPain bodilyPain pained : Kind → Prop)
    (aerial : hasAirBody aerialCase ∧ bodilyPain aerialCase)
    (incorporeal : ¬ hasAirBody incorporealCase ∧ contactPain incorporealCase)
    (bodily : ∀ w, bodilyPain w → pained w)
    (spiritual : ∀ w, contactPain w → pained w)
    : (pained aerialCase ∧ pained incorporealCase) ∧ ¬ (∀ w, pained w → hasAirBody w) := by
  have h := spiritual _ incorporeal.2
  exact ⟨⟨bodily _ aerial.2,h⟩,fun all => incorporeal.1 (all _ h)⟩

/-- ST I. 54.5, ad 1 Sensing as a name for certain apprehension. -/
theorem a_shared_certainty_of_apprehension_can_explain_the_name_sense_without_a_shared_organ
    (Kind : Type)
    (senseCase judgmentCase : Kind)
    (certain calledSense organic : Kind → Prop)
    (cases : certain senseCase ∧ organic senseCase ∧ certain judgmentCase ∧ ¬ organic judgmentCase)
    (usage : ∀ a, certain a → calledSense a)
    : (calledSense senseCase ∧ calledSense judgmentCase) ∧ ¬ (∀ a, calledSense a → organic a) := by
  have j := usage _ cases.2.2.1
  exact ⟨⟨usage _ cases.1,j⟩,fun all => cases.2.2.2 (all _ j)⟩

/-- ST I. 54.5, ad 1 Experience compared by its objects. -/
theorem an_intellectual_knowledge_of_an_individuating_feature_supplies_a_shared_object_for_experience_without_a_shared_sense_power
    (Person Kind : Type)
    (thing : Person)
    (individual knownSingularly bySense : Person → Prop)
    (formOf : Person → Kind)
    (presentsMatter presentsForm : Kind → Person → Prop)
    (thisOne : individual thing)
    (representation : ∀ x, individual x → presentsMatter (formOf x) x ∧ presentsForm (formOf x) x)
    (whole : ∀ f x, presentsMatter f x → presentsForm f x → knownSingularly x)
    (manner : ¬ bySense thing)
    : (knownSingularly thing ∧ ¬ bySense thing) ∧ ¬ (∀ x, knownSingularly x → bySense x) := by
  have k := impressed_species_disclose_individuating_features Person Kind individual formOf presentsMatter presentsForm knownSingularly representation whole thing thisOne
  exact ⟨⟨k,manner⟩,fun all => manner (all _ k)⟩

/-- ST I. 54.5, ad 1 Memory in the mind. -/
theorem retaining_an_intelligible_content_can_count_as_memory_when_the_sensory_faculty_is_absent
    (Kind : Type)
    (angel : Kind)
    (retains attends hasSensoryMemory calledMemory : Kind → Prop)
    (possession : retains angel ∧ ¬ attends angel)
    (organ : ¬ hasSensoryMemory angel)
    (augustine : ∀ x, retains x → calledMemory x)
    : (calledMemory angel ∧ ¬ attends angel) ∧ ¬ (∀ x, calledMemory x → hasSensoryMemory x) := by
  have h := augustine _ possession.1
  exact ⟨⟨h,possession.2⟩,fun all => organ (all _ h)⟩

/-- ST I. 54.5, ad 1 The disordered fancy of a demon. -/
theorem a_practical_error_about_the_good_and_mistaking_a_dream_image_for_its_object_can_share_error_through_different_faculties
    (Kind : Type)
    (dream practical : Kind)
    (imageTakenAsThing falseGood mistaken throughImagination : Kind → Prop)
    (dreamer : imageTakenAsThing dream ∧ throughImagination dream)
    (demon : falseGood practical ∧ ¬ throughImagination practical)
    (illusion : ∀ x, imageTakenAsThing x → mistaken x)
    (misjudgment : ∀ x, falseGood x → mistaken x)
    : (mistaken dream ∧ mistaken practical) ∧ ¬ (∀ x, mistaken x → throughImagination x) := by
  have h := misjudgment _ demon.1
  exact ⟨⟨illusion _ dreamer.1,h⟩,fun all => demon.2 (all _ h)⟩

end Aquinas.Prima
