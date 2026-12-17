import Scholasticism.Aquinas.TheIronSawTheHumanHandAndTheOrientationOfLivingThings

namespace Aquinas.Prima

/-- ST I. 91.4, arg. 1 The formula of the other days. -/
theorem a_change_in_the_narrators_formula_does_not_entail_a_change_in_the_maker_of_its_subject
    (Work Form : Type)
    (human other : Work)
    (formula : Work → Form)
    (divineWork : Work → Prop)
    (same : divineWork human ∧ divineWork other)
    (different : formula human ≠ formula other)
    : (divineWork human ∧ divineWork other) ∧ ¬ (∀ x y, divineWork x → divineWork y → formula x = formula y) := by
  exact ⟨same,fun all => different (all _ _ same.1 same.2)⟩

/-- ST I. 91.4, arg. 2 The plural after immediate formation. -/
theorem a_plural_of_speakers_entails_two_creative_sources_only_if_distinct_persons_must_act_by_distinct_powers
    (Person Power : Type)
    (first second : Person)
    (speaks : Person → Prop)
    (power : Person → Power)
    (plural : speaks first ∧ speaks second ∧ first ≠ second)
    (common : power first = power second)
    : (∃ x y, speaks x ∧ speaks y ∧ x ≠ y ∧ power x = power y) ∧ ¬ (∀ x y, speaks x → speaks y → x ≠ y → power x ≠ power y) := by
  exact ⟨⟨first,second,plural.1,plural.2.1,plural.2.2,common⟩,fun all => all _ _ plural.1 plural.2.1 plural.2.2 common⟩

/-- ST I. 91.4, arg. 3 The sequence of the two statements. -/
theorem a_second_clause_about_the_breath_can_explain_the_first_clause_without_introducing_a_later_act
    (Clause Event : Type)
    (formed breathed : Clause)
    (position : Clause → Nat)
    (event : Clause → Event)
    (order : position formed < position breathed)
    (exposition : event formed = event breathed)
    : formed ≠ breathed ∧ ¬ (∀ x y, position x < position y → event x ≠ event y) := by
  exact ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ order),fun law => law _ _ order exposition⟩

/-- ST I. 91.4, arg. 4 The heart and the face. -/
theorem presence_of_the_soul_throughout_the_body_does_not_require_naming_every_place_in_which_life_is_exercised
    (Part : Type)
    (face heart : Part)
    (alive manifests named : Part → Prop)
    (presence : alive face ∧ alive heart)
    (sign : manifests face)
    (naming : ∀ p, manifests p → named p)
    (different : face ≠ heart)
    : (named face ∧ alive heart) ∧ ¬ (∀ p, named p → p = heart) := by
  have h := naming _ sign
  exact ⟨⟨h,presence.2⟩,fun all => different (all _ h)⟩

/-- ST I. 91.4, arg. 5 Two predicates under a single date. -/
theorem a_sixth_day_statement_about_soul_and_sex_requires_distinguishing_what_is_actual_from_what_is_causally_provided
    (Feature : Type)
    (image sex : Feature)
    (actual provided : Feature → Prop)
    (soul : actual image)
    (body : provided sex ∧ ¬ actual sex)
    : actual image ∧ image ≠ sex ∧ ¬ (∀ f, provided f → actual f) := by
  exact ⟨soul,fun eq => body.2 (eq ▸ soul),fun rule => body.2 (rule _ body.1)⟩

/-- ST I. 91.4, s. c. The short appeal to Scriptural authority. -/
theorem the_authority_of_the_text_and_the_appropriateness_of_every_proposed_explanation_are_distinct_claims
    (Reading Claim : Type)
    (candidate : Reading)
    (clause : Claim)
    (denies : Reading → Claim → Prop)
    (warranted : Claim → Prop)
    (sound : Reading → Prop)
    (text : warranted clause)
    (conflict : denies candidate clause)
    (rule : ∀ r c, sound r → warranted c → ¬ denies r c)
    : ¬ sound candidate ∧ ¬ (∀ r c, warranted c → sound r) := by
  have no := fun h => rule _ _ h text conflict
  exact ⟨no,fun all => no (all _ _ text)⟩

/-- ST I. 91.4, ad 1 Augustine’s two Psalms about divine hands. -/
theorem augustines_heavens_and_dry_land_both_count_as_divine_handwork_without_sharing_the_specifically_intellectual_image
    (Work : Type)
    (human heavens land : Work)
    (divineWork image : Work → Prop)
    (sky : divineWork heavens)
    (humanImage : image human)
    (other : ¬ image heavens)
    (earth : divineWork land ∧ ¬ image land)
    : (image human ∧ divineWork heavens ∧ divineWork land) ∧ ¬ (∀ x, divineWork x → image x) ∧ human ≠ land := by
  have h := divine_workmanship_is_shared_by_humankind_and_the_heavens Work human heavens divineWork image sky humanImage other
  exact ⟨⟨h.2,sky,earth.1⟩,h.1,fun eq => earth.2 (eq ▸ h.2)⟩

/-- ST I. 91.4, ad 2 The plural and the singular exemplar. -/
theorem the_other_person_addressed_in_let_us_make_shares_the_exemplar_which_excludes_a_creaturely_angel_from_that_role
    (Person Model : Type)
    (speaker : Person)
    (speaks angel : Person → Prop)
    (nature : Person → Model)
    (model : Model)
    (plural : ∃ p, speaks p ∧ p ≠ speaker)
    (oneImage : ∀ p, speaks p → nature p = model)
    (address : speaks speaker)
    (foreign : ∀ p, angel p → nature p ≠ nature speaker)
    : ∃ p, speaks p ∧ p ≠ speaker ∧ ¬ angel p ∧ nature p = nature speaker := by
  obtain ⟨p,h,ne,no⟩ := Lombard.the_addressee_sharing_the_speakers_image_cannot_be_an_angel speaker speaks angel nature model plural oneImage address foreign
  exact ⟨p,h,ne,no,(oneImage _ h).trans (oneImage _ address).symm⟩

/-- ST I. 91.4, ad 3 The order of institution and the order of prose. -/
theorem original_integrity_excludes_an_interval_with_only_one_of_the_two_parts_of_the_first_human
    (bodyStart soulStart : Nat)
    (bodyAlone soulAlone : Prop)
    (earlierBody : bodyStart < soulStart → bodyAlone)
    (earlierSoul : soulStart < bodyStart → soulAlone)
    (integrity : ¬ bodyAlone ∧ ¬ soulAlone)
    : bodyStart = soulStart := by
  have a : ¬ bodyStart < soulStart := fun h => integrity.1 (earlierBody h)
  have b : ¬ soulStart < bodyStart := fun h => integrity.2 (earlierSoul h)
  omega

/-- ST I. 91.4, ad 3 John’s sign and Paul’s use of Genesis. -/
theorem pauls_application_to_the_first_animal_life_and_johns_distinct_gift_explain_why_identical_breathing_imagery_does_not_settle_its_referent
    (Event : Type)
    (genesis john : Event)
    (explainsAnimalLife mereGift animates breathSign : Event → Prop)
    (paul : explainsAnimalLife genesis)
    (rival : ∀ x, mereGift x → ¬ explainsAnimalLife x)
    (alternatives : animates genesis ∨ mereGift genesis)
    (parallels : breathSign genesis ∧ breathSign john)
    (laterGift : mereGift john)
    : (animates genesis ∧ ¬ mereGift genesis) ∧ (breathSign john ∧ mereGift john) ∧ ¬ (∀ x, breathSign x → mereGift x) := by
  have life := the_living_soul_clause_identifies_the_breath_as_animation Event genesis explainsAnimalLife mereGift animates paul rival alternatives
  have no := fun h => rival _ h paul
  exact ⟨⟨life,no⟩,⟨parallels.2,laterGift⟩,fun all => no (all _ parallels.1)⟩

/-- ST I. 91.4, ad 4 The face as a sign of living activity. -/
theorem naming_the_face_by_its_manifest_operations_does_not_confine_the_soul_to_the_face
    (Part : Type)
    (face hand : Part)
    (organs manifest named lives : Part → Prop)
    (senses : organs face)
    (appearance : ∀ p, organs p → manifest p)
    (wording : ∀ p, manifest p → named p)
    (whole : lives face ∧ lives hand)
    (distinct : hand ≠ face)
    : (named face ∧ lives face ∧ lives hand) ∧ ¬ (∀ p, lives p → p = face) := by
  have h := the_sensible_organs_explain_the_narrative_reference_to_the_face Part face organs manifest named senses appearance wording
  exact ⟨⟨h,whole⟩,fun rule => distinct (rule _ whole.2)⟩

/-- ST I. 91.4, ad 5 The common date and the two modes of presence. -/
theorem simultaneous_days_make_the_soul_created_with_the_angels_present_on_the_sixth_while_the_body_can_be_provided_causally
    (Day Time : Type)
    (first sixth : Day)
    (date : Day → Time)
    (soulAt bodyActual bodyProvided : Time → Prop)
    (same : date first = date sixth)
    (soul : soulAt (date first))
    (cause : bodyProvided (date sixth))
    (laterActual : ¬ bodyActual (date sixth))
    : (soulAt (date sixth) ∧ bodyProvided (date sixth) ∧ ¬ bodyActual (date sixth)) ∧ ¬ (∀ t, bodyProvided t → bodyActual t) := by
  have h := simultaneous_six_days_place_the_soul_at_the_sixth Day Time first sixth date soulAt same soul
  exact ⟨⟨h,cause,laterActual⟩,fun law => laterActual (law _ cause)⟩

end Aquinas.Prima
