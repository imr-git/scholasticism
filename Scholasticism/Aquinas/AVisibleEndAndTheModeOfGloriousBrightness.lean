import Scholasticism.Aquinas.TheEndsOfHealingAndTransformationOfMatter

namespace Aquinas.AVisibleEndAndTheModeOfGloriousBrightness

/-- III.45.1, arg. 1. The first objection construes transfiguration as a change of bodily form possible only in a phantasm. The inference requires a link from this reported appearance to unreality. -/
theorem an_apparent_change_of_shape_would_exclude_a_real_body_if_it_required_an_exchange_of_bodily_substance
    {B : Type}
    (body : B)
    (trueBody transfigured : B → Prop)
    (christ : trueBody body)
    (objection : ∀ b, transfigured b → ¬ trueBody b) :
    ¬ transfigured body := fun changed => objection _ changed christ

/-- III.45.1, ad 1. Jerome reads Matthew’s account of face and garments as an altered appearance. Distinct brightness at two moments can belong to the same body. The argument takes continuity as the Gospel interpretation rather than deriving it from brightness alone. -/
theorem increased_brightness_of_one_and_the_same_face_does_not_require_a_replacement_of_the_body
    {T B L : Type}
    (before during : T)
    (body : T → B)
    (brightness : T → L)
    (continuity : body before = body during)
    (changed : brightness before ≠ brightness during) :
    (body before = body during ∧ brightness before ≠ brightness during) ∧ ¬ (∀ s t, body s = body t → brightness s = brightness t) := ⟨⟨continuity,changed⟩,fun fixed => changed (fixed _ _ continuity)⟩

/-- III.45.1, arg. 2. The objector distinguishes shape and sensible quality in Aristotle’s categories. Calling a change in brightness a transfiguration is excluded only if the wider description of visible appearance is unavailable. -/
theorem distinct_categories_of_figure_and_brightness_rule_out_the_title_only_if_the_word_figure_is_used_in_one_strict_sense
    {Q : Type}
    (light : Q)
    (strictFigure mayDescribeAsTransfiguration : Q → Prop)
    (categories : ¬ strictFigure light)
    (restriction : ∀ q, mayDescribeAsTransfiguration q → strictFigure q) :
    ¬ mayDescribeAsTransfiguration light := fun name => categories (restriction _ name)

/-- III.45.1, ad 2. Aquinas refers both shape and visible brightness of an opaque body to its surface. This common location supplies an extended use of transfiguration without making brightness an instance of geometric figure. -/
theorem brightness_at_the_surface_can_change_visible_appearance_while_the_strict_geometrical_figure_remains
    {Q : Type}
    (light : Q)
    (onSurface affectsAppearance geometricalFigure : Q → Prop)
    (body : onSurface light)
    (appearance : ∀ q, onSurface q → affectsAppearance q)
    (category : ¬ geometricalFigure light) :
    (affectsAppearance light ∧ ¬ geometricalFigure light) ∧ ¬ (∀ q, affectsAppearance q → geometricalFigure q) := by
  have seen := appearance light body
  exact ⟨⟨seen,category⟩,fun all => category (all light seen)⟩

/-- III.45.1, arg. 3. The objection lists brightness, agility, subtlety and impassibility. Their association in a glorified body does not yet tell which can be exhibited in a single display. The objector needs an additional joint manifestation rule. -/
theorem the_presence_of_four_endowments_in_glory_requires_their_joint_display_only_if_manifesting_one_requires_manifesting_them_all
    {G : Type}
    (brightness agility : G)
    (gift visible : G → Prop)
    (gifts : gift brightness ∧ gift agility)
    (one : visible brightness)
    (joint : ∀ x y, gift x → gift y → visible x → visible y) :
    visible agility := joint _ _ gifts.1 gifts.2 one

/-- III.45.1, ad 3. Aquinas distinguishes brightness visible in the person from gifts recognized by the way the body moves, acts, or undergoes something. He adduces other events illustrating them, so their absence from this immediate aspect does not establish exclusion from future glory. -/
theorem brightness_can_be_seen_of_a_person_at_rest_whereas_agility_requires_an_act_indicating_it
    {G : Type}
    (brightness agility : G)
    (immediate needsMotion : G → Prop)
    (aspect : immediate brightness)
    (occasion : needsMotion agility)
    (condition : ∀ g, needsMotion g → ¬ immediate g) :
    (immediate brightness ∧ ¬ immediate agility) ∧ brightness ≠ agility := by
  have different := condition agility occasion
  exact ⟨⟨aspect,different⟩,fun eq => different (eq ▸ aspect)⟩

/-- III.45.1, s. c.. Matthew 17:1–2 names Peter, James and John as those taken apart and before whom the transfiguration occurs. The distinct witnesses anchor the later question of their selection. -/
theorem matthews_identification_of_three_disciples_supplies_witnesses_for_the_event_on_the_mountain
    {P : Type}
    (peter james john : P)
    (present : P → Prop)
    (matthew : present peter ∧ present james ∧ present john)
    (distinct : peter ≠ james) :
    (present peter ∧ present james ∧ present john) ∧ (∃ p q, present p ∧ present q ∧ p ≠ q) := ⟨matthew,⟨peter,james,matthew.1,matthew.2.1,distinct⟩⟩

/-- III.45.2, arg. 1. The first objection cites a gloss attributed to Bede. Beginning from mortality it infers that the light cannot belong to glory. This requires identifying glorious light with its enduring mode in an immortal body. -/
theorem similitude_to_future_immortality_excludes_real_glorious_brightness_only_if_the_light_already_entails_an_immortal_body
    {E : Type}
    (mountain : E)
    (immortal gloriousLight : E → Prop)
    (mortality : ¬ immortal mountain)
    (identityOfMode : ∀ e, gloriousLight e → immortal e) :
    ¬ gloriousLight mountain := fun light => mortality (identityOfMode _ light)

/-- III.45.2, ad 1. Aquinas distinguishes the brightness of glory from the brightness of a body already in the enduring state of glory. The central distinction supplies the counterexample, and the continuing passibility of the body is stated independently. -/
theorem a_genuine_brightness_of_glory_can_be_shown_before_the_body_has_the_permanent_mode_of_immortality
    {E : Type}
    (mountain : E)
    (glorious permanent passible : E → Prop)
    (light : glorious mountain)
    (temporary : ¬ permanent mountain)
    (flesh : passible mountain) :
    ¬ (∀ e, glorious e → permanent e) ∧ (glorious mountain ∧ passible mountain) := ⟨Aquinas.Tertia.a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift E mountain glorious permanent light temporary,⟨light,flesh⟩⟩

/-- III.45.2, arg. 2. The second objection takes a gloss on Luke 9 about a representation of future beatitude and infers that the present appearance lacks that future reality. The point valid without further premises concerns numerical identification of the appearance with the complete abiding state. -/
theorem an_image_of_the_future_state_is_not_the_complete_future_state_it_images
    {S : Type}
    (present future : S)
    (imageOf : S → S → Prop)
    (gloss : imageOf present future)
    (distinction : ∀ s, ¬ imageOf s s) :
    present ≠ future := fun eq => distinction _ (eq ▸ gloss)

/-- III.45.2, ad 2. Aquinas applies the term image to the full perfected state of the body rather than to the reality of light at this moment. Real brightness and representative function can thus coincide. -/
theorem real_present_light_can_image_the_future_perfection_without_exhausting_it
    {E : Type}
    (mountain : E)
    (realLight imagesGlory fullState : E → Prop)
    (reality : realLight mountain)
    (icon : imagesGlory mountain ∧ ¬ fullState mountain) :
    (realLight mountain ∧ imagesGlory mountain) ∧ ¬ (∀ e, realLight e → fullState e) := ⟨⟨reality,icon.1⟩,fun all => icon.2 (all _ reality)⟩

/-- III.45.2, arg. 3. The objection observes radiance in garments and cloud as well as in the body, then applies the restriction of bodily glory to human bodies. Equating every luminous appearance with possessing bodily glory produces the inconsistency. -/
theorem brightness_in_a_garment_would_exclude_the_glory_of_the_body_only_if_every_visible_brightness_were_glory_in_the_same_sense
    {S : Type}
    (garment : S)
    (shines humanBody gloriousBody : S → Prop)
    (garments : shines garment ∧ ¬ humanBody garment)
    (restriction : ∀ s, gloriousBody s → humanBody s) :
    ¬ (∀ s, shines s → gloriousBody s) := fun all => garments.2 (restriction _ (all _ garments.1))

/-- III.45.2, ad 3. Gregory reads Christ’s garments as signifying the saints who will cling to him. The signs and their bearers can therefore be assigned different types. The comparison of their brightness to sun and snow belongs to the article’s received Latin. -/
theorem garments_can_signify_the_future_glory_of_persons_whose_bodies_are_the_bearers_of_the_glory
    {S P : Type}
    (garment : S)
    (saint : P)
    (shines : S → Prop)
    (signifies : S → P → Prop)
    (glorified : P → Prop)
    (image : shines garment ∧ signifies garment saint)
    (future : glorified saint) :
    ∃ s p, shines s ∧ signifies s p ∧ glorified p := ⟨garment,saint,image.1,image.2,future⟩

/-- III.45.2, s. c.. Jerome and Chrysostom connect the mountain with the future coming in glory. The comparison establishes a present showing oriented toward strengthening the disciples in face of the Passion, while leaving open the mode in which the showing exists. -/
theorem the_fathers_testimony_treats_the_light_as_a_present_preview_of_the_same_future_glory
    {E : Type}
    (mountain future : E)
    (appears : E → Prop)
    (previews : E → E → Prop)
    (jerome : appears mountain)
    (chrysostom : previews mountain future) :
    ∃ e, appears e ∧ previews e future := ⟨mountain,jerome,chrysostom⟩

/-- III.45.1, co.. Aquinas compares knowing a destination with undertaking the difficult journey to it. III.34.4 already distinguishes the initially possessed vision from bodily glorification through the Passion. The sign can thus show the followers a genuine future end without postponing the vision of Christ’s own soul. -/
theorem the_sight_of_the_bodys_future_glory_can_encourage_followers_even_when_the_glory_of_christs_soul_is_already_possessed
    {G : Type}
    (soul body : G)
    (possessed throughPassion shown encourage : G → Prop)
    (vision : possessed soul)
    (already : ¬ throughPassion soul)
    (risen : throughPassion body)
    (sign : shown body)
    (purpose : ∀ g, throughPassion g → shown g → encourage g) :
    (possessed soul ∧ soul ≠ body) ∧ encourage body := ⟨(Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision.the_priority_of_merit_for_bodily_glory_supplies_no_priority_requirement_for_the_already_possessed_vision soul body possessed throughPassion vision already risen).1,purpose _ risen sign⟩

end Aquinas.AVisibleEndAndTheModeOfGloriousBrightness
