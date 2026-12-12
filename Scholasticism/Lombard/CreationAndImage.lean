import Scholasticism.Lombard.AngelicCreation
namespace Lombard

/-- II.10.1–2. A conditional refutation distinguishes an order name used of membership from one used of ministry. -/
theorem isaiahs_seraph_tests_the_rule_for_external_mission {Angel : Type}
    (messenger : Angel)
    (high sent : Angel → Prop)
    (mission : sent messenger)
    (rankReading : high messenger) :
    ¬ (∀ a, high a → ¬ sent a) := by
  exact fun rule => rule messenger rankReading mission

/-- II.11.1 §§3–4. The inequality underlies Lombard’s conclusion that more than one person can be assigned to an angel. -/
theorem number_of_people_exceeds_individual_guardian_slots
    (people elect guardians : Nat)
    (numberOfAngels : guardians = elect)
    (humanPopulation : elect < people) :
    ¬ (people ≤ guardians) := by
  omega

/-- II.12.1–6. Augustine’s privative language and the scriptural naming of darkness concern different subjects of predication. -/
theorem absence_of_light_allows_a_created_dark_medium {Medium : Type}
    (air : Medium)
    (created lit dark : Medium → Prop)
    (material : created air)
    (beforeLight : ¬ lit air)
    (privation : ∀ m, dark m ↔ ¬ lit m) :
    ∃ m, created m ∧ dark m ∧ ¬ lit m := by
  exact ⟨air, material, (privation air).mpr beforeLight, beforeLight⟩

/-- II.13.1–7. Augustine excludes the bodily, temporal reading of divine speech. -/
theorem the_creative_word_is_not_a_successive_sound {Reality : Type}
    (word light : Reality)
    (audibleSequence mutable newlyFormed : Reality → Prop)
    (unchanging : ¬ mutable word)
    (voice : ∀ x, audibleSequence x → mutable x)
    (effect : newlyFormed light)
    (formation : ∀ x, newlyFormed x → mutable x) :
    ¬ audibleSequence word ∧ word ≠ light := by
  exact ⟨fun h => unchanging (voice word h), fun h => unchanging (h ▸ formation light effect)⟩

/-- II.14.1–10. Distinguish the daily wording of the narrative from the common goodness of the works. -/
theorem second_day_refutes_goodness_only_if_expressly_named {Day : Type}
    (second : Day)
    (divineWork good explicitVerdict : Day → Prop)
    (firmament : divineWork second)
    (goodness : ∀ d, divineWork d → good d)
    (silence : ¬ explicitVerdict second) :
    good second ∧ ¬ (∀ d, good d → explicitVerdict d) := by
  have goodDay := goodness second firmament
  exact ⟨goodDay, fun h => silence (h second goodDay)⟩

/-- II.14.9–11. Days of the first triad supply elapsed time before the luminaries used to mark periods and weather. -/
theorem the_first_days_precede_their_stellar_markers {Day : Type}
    (firstDay : Day)
    (elapsed markedByLuminaries : Day → Prop)
    (triad : elapsed firstDay)
    (beforeFourth : ¬ markedByLuminaries firstDay) :
    ¬ (∀ d, elapsed d → markedByLuminaries d) := by
  exact fun rule => beforeFourth (rule firstDay triad)

/-- II.15.1–10. Distinguish making a new kind from an actual work administering existing kinds. -/
theorem sabbath_rest_coexists_with_the_governance_of_creation {Work : Type}
    (governance : Work)
    (occursOnSabbath establishesKind : Work → Prop)
    (continues : occursOnSabbath governance)
    (cessation : ∀ a, occursOnSabbath a → ¬ establishesKind a) :
    (∃ a, occursOnSabbath a ∧ ¬ establishesKind a) ∧ ¬ (∀ a, ¬ occursOnSabbath a) := by
  exact ⟨⟨governance, continues, cessation governance continues⟩, fun h => h governance continues⟩

/-- II.16.1–4. The human image and the consubstantial Son separate two readings of image. -/
theorem created_image_does_not_entail_equality_with_exemplar {Subject : Type}
    (human son : Subject)
    (image equalToExemplar begotten : Subject → Prop)
    (humanImage : image human)
    (finiteLikeness : ¬ equalToExemplar human)
    (naturalBirth : begotten son)
    (equality : ∀ x, begotten x → equalToExemplar x) :
    equalToExemplar son ∧ ¬ (∀ x, image x → equalToExemplar x) := by
  exact ⟨equality son naturalBirth, fun h => finiteLikeness (h human humanImage)⟩

/-- II.17.1–3. By nature the created soul admits change, unlike the divine substance. -/
theorem mutable_soul_cannot_be_a_share_of_immutable_deity {Being : Type}
    (soul : Being)
    (divinePortion mutable : Being → Prop)
    (changing : mutable soul)
    (immutable : ∀ x, divinePortion x → ¬ mutable x) :
    ¬ divinePortion soul := by
  exact fun h => immutable soul h changing

/-- II.17.4–7. The goodness of the tree survives its being the occasion of a prohibition’s breach. -/
theorem tree_named_by_transgression_can_be_naturally_good {Thing : Type}
    (tree : Thing)
    (created good occasion : Thing → Prop)
    (garden : created tree)
    (works : ∀ x, created x → good x)
    (disobedience : occasion tree) :
    ∃ x, occasion x ∧ good x := by
  exact ⟨tree, disobedience, works tree garden⟩

/-- II.18.1–7. Material continuity and absence of a particular seminal principle are compatible in Eve’s formation. -/
theorem prior_material_is_not_a_seminal_cause_of_every_form {Effect : Type}
    (formation : Effect)
    (priorMaterial seminal ordinary : Effect → Prop)
    (rib : priorMaterial formation)
    (special : ¬ seminal formation)
    (naturalCourse : ∀ x, ordinary x → seminal x) :
    priorMaterial formation ∧ ¬ ordinary formation := by
  exact ⟨rib, fun h => special (naturalCourse formation h)⟩

/-- II.19.1–6. The witnesses express possible survival and possible death before confirmation in immortality. -/
theorem original_and_resurrection_immortality_have_different_strength {Course : Type}
    (adamic risen dies : Course → Prop)
    (survival : ∃ c, adamic c ∧ ¬ dies c)
    (mortality : ∃ c, adamic c ∧ dies c)
    (incorruptible : ∀ c, risen c → ¬ dies c) :
    (∃ c, adamic c ∧ ¬ dies c) ∧ ¬ (∀ c, adamic c → ¬ dies c) ∧ ¬ (∃ c, risen c ∧ dies c) := by
  obtain ⟨c, possible, fatal⟩ := mortality
  exact ⟨survival, fun secured => secured c possible fatal, fun ⟨r, state, death⟩ => incorruptible r state death⟩

end Lombard
