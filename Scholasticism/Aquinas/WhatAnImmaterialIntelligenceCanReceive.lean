import Scholasticism.Aquinas.AnIntellectualCreatureAndTheLimitsOfItsNature

namespace Aquinas.Prima

/-- ST I. 50.2, arg. 1 Does the genus supply a matter for every substance. -/
theorem classifying_a_substance_by_genus_and_difference_gives_two_material_principles_only_under_a_uniform_constitutive_reading
    (Kind : Type)
    (angel : Kind)
    (genusBasis differenceBasis : Kind → Kind)
    (inGenus compound : Kind → Prop)
    (classification : inGenus angel)
    (distinctBases : ∀ x, inGenus x → genusBasis x ≠ differenceBasis x)
    (condition : ∀ x, inGenus x → genusBasis x ≠ differenceBasis x → compound x)
    : (genusBasis angel ≠ differenceBasis angel) ∧ compound angel := by
  have d := distinctBases _ classification
  exact ⟨d,condition _ classification d⟩

/-- ST I. 50.2, arg. 2 What Boethius says about a simple form. -/
theorem receiving_and_underlying_would_imply_matter_if_there_were_only_one_way_to_receive_a_form
    (Kind : Type)
    (angel form : Kind)
    (receives : Kind → Kind → Prop)
    (underlies material : Kind → Prop)
    (angelic : receives angel form ∧ underlies angel)
    (uniform : ∀ x q, receives x q → underlies x → material x)
    : material angel ∧ ¬ (∀ x, underlies x → ¬ material x) := by
  have m := uniform _ _ angelic.1 angelic.2
  exact ⟨m,fun all => all _ angelic.2 m⟩

/-- ST I. 50.2, arg. 3 The inference from form alone to pure act. -/
theorem if_matter_were_the_only_ground_of_potentiality_every_immaterial_form_would_be_pure_act
    (Kind : Type)
    (angel god : Kind)
    (hasMatter pureAct : Kind → Prop)
    (different : angel ≠ god)
    (reserved : ∀ x, pureAct x → x = god)
    (onlyMatter : ∀ x, ¬ hasMatter x → pureAct x)
    : ¬ pureAct angel ∧ ¬ (¬ hasMatter angel) := by
  have n := fun h => different (reserved _ h)
  exact ⟨n,fun m => n (onlyMatter _ m)⟩

/-- ST I. 50.2, arg. 4 What kind of finitude is being inferred. -/
theorem a_finite_angel_would_require_matter_if_every_kind_of_limitation_were_material_contraction
    (Kind : Type)
    (angel : Kind)
    (created finite receivedInMatter : Kind → Prop)
    (creature : created angel)
    (limit : ∀ x, created x → finite x)
    (generalization : ∀ x, finite x → receivedInMatter x)
    : finite angel ∧ receivedInMatter angel := by
  have f := limit _ creature
  exact ⟨f,generalization _ f⟩

/-- ST I. 50.2, s. c. The first created minds in Divine Names. -/
theorem the_dionysian_description_of_the_first_minds_excludes_matter_in_them_on_the_stated_reading_of_immaterial
    (Kind : Type)
    (angel : Kind)
    (firstMind incorporeal immaterial hasMatter : Kind → Prop)
    (order : firstMind angel)
    (testimony : ∀ x, firstMind x → incorporeal x ∧ immaterial x)
    (meaning : ∀ x, immaterial x → ¬ hasMatter x)
    : (incorporeal angel ∧ immaterial angel) ∧ ¬ hasMatter angel := by
  have t := testimony _ order
  exact ⟨t,meaning _ t.2⟩

/-- ST I. 50.2, co. The conceptual distinction in the argument attributed to Ibn Gabirol. -/
theorem a_common_predicate_and_a_differentia_do_not_by_logic_alone_identify_two_distinct_constituents
    (Person Kind : Type)
    (angel body ground : Person)
    (broad special : Kind)
    (applies : Kind → Person → Prop)
    (basis : Kind → Person)
    (extension : (applies broad angel ∧ applies broad body) ∧ (applies special angel ∧ ¬ applies special body))
    (assignment : basis broad = ground ∧ basis special = ground)
    : (broad ≠ special ∧ basis broad = basis special) ∧ ¬ (∀ x y, x ≠ y → basis x ≠ basis y) := by
  have d : broad ≠ special := fun e => extension.2.2 (e ▸ extension.1.2)
  have same := assignment.1.trans assignment.2.symm
  exact ⟨⟨d,same⟩,fun all => all _ _ d same⟩

/-- ST I. 50.2, co. Aquinas’s dilemma about one universal matter. -/
theorem the_same_piece_cannot_serve_as_the_subject_of_opposed_spiritual_and_bodily_forms_while_distinct_pieces_invoke_quantity
    (Kind : Type)
    (spiritPart bodilyPart : Kind)
    (spiritual corporeal quantified : Kind → Prop)
    (piecesOfOne : Kind → Kind → Prop)
    (forms : spiritual spiritPart ∧ corporeal bodilyPart)
    (opposed : ∀ x, spiritual x → ¬ corporeal x)
    (division : ∀ x y, piecesOfOne x y → x ≠ y → quantified x)
    (immaterial : ¬ quantified spiritPart)
    : (spiritPart ≠ bodilyPart ∧ ¬ piecesOfOne spiritPart bodilyPart) ∧ ¬ (spiritPart = bodilyPart ∨ piecesOfOne spiritPart bodilyPart) := by
  have d : spiritPart ≠ bodilyPart := fun e => opposed _ forms.1 (e ▸ forms.2)
  have no := fun h => immaterial (division _ _ h d)
  exact ⟨⟨d,no⟩,fun h => h.elim d no⟩

/-- ST I. 50.2, co. The account based on intellectual operation. -/
theorem the_universal_object_of_an_intellectual_act_excludes_material_reception_under_the_rule_about_individuation
    (Person Kind : Type)
    (mind : Person)
    (form : Kind)
    (understandsUniversally receivesAsIndividual : Person → Kind → Prop)
    (intrinsicMatter : Person → Prop)
    (act : understandsUniversally mind form)
    (incompatible : ∀ x f, understandsUniversally x f → ¬ receivesAsIndividual x f)
    (manner : ∀ x f, intrinsicMatter x → understandsUniversally x f → receivesAsIndividual x f)
    : (understandsUniversally mind form ∧ ¬ receivesAsIndividual mind form) ∧ ¬ intrinsicMatter mind := by
  have no := incompatible _ _ act
  exact ⟨⟨act,no⟩,fun m => no (manner _ _ m act)⟩

/-- ST I. 50.2, co. Why the mode of cognition need not reproduce the mode of the thing. -/
theorem one_mode_of_human_understanding_can_simplify_the_material_and_analyze_the_immaterial_without_mirroring_its_constitution
    (Kind : Type)
    (material angel : Kind)
    (reallyComposite manyNotions : Kind → Prop)
    (below : reallyComposite material ∧ ¬ manyNotions material)
    (above : ¬ reallyComposite angel ∧ manyNotions angel)
    : (¬ (∀ x, reallyComposite x → manyNotions x) ∧ ¬ (∀ x, manyNotions x → reallyComposite x)) ∧ material ≠ angel := by
  exact ⟨⟨fun h => below.2 (h _ below.1),fun h => above.1 (h _ above.2)⟩,fun e => above.1 (e ▸ below.1)⟩

/-- ST I. 50.2, ad 1 Genus and difference in one immaterial grade. -/
theorem a_single_determinate_grade_can_satisfy_both_a_general_and_a_specific_description
    (lower : Nat)
    : (lower+1 ≠ lower+2) ∧ ((0 < lower+1 ∧ 0 < lower+2) ∧ ¬ (∀ n : Nat, 0 < n → n = lower+1)) := by
  refine ⟨by omega,⟨by omega,by omega⟩,?_⟩
  intro all
  have e := all (lower+2) (by omega)
  omega

/-- ST I. 50.2, ad 2 Two modes of reception. -/
theorem knowing_fire_through_its_intelligible_form_does_not_make_the_knower_an_instance_of_fire
    (Person Kind : Type)
    (thinker : Person)
    (fire : Kind)
    (knows materialReception instanceOf : Person → Kind → Prop)
    (knowledge : knows thinker fire)
    (human : ¬ instanceOf thinker fire)
    (constitution : ∀ x f, materialReception x f → instanceOf x f)
    : (knows thinker fire ∧ ¬ materialReception thinker fire) ∧ ¬ (∀ x f, knows x f → materialReception x f) := by
  have no := fun r => human (constitution _ _ r)
  exact ⟨⟨knowledge,no⟩,fun all => no (all _ _ knowledge)⟩

/-- ST I. 50.2, ad 3 Form as actuality and form as the recipient of being. -/
theorem a_subsistent_form_can_be_immaterial_yet_receptive_with_respect_to_its_own_act_of_being
    (Kind : Type)
    (angel god : Kind)
    (essence existence : Kind → Kind)
    (withoutMatter receivesBeing pureAct receptive potential : Kind → Prop)
    (creature : withoutMatter angel ∧ essence angel ≠ existence angel)
    (divineReception : essence god ≠ existence god → receptive (essence god))
    (actuality : ∀ e, receptive e → potential e)
    (purity : ¬ potential (essence god))
    (reception : ∀ x, essence x ≠ existence x → receivesBeing x)
    (pure : ∀ x, pureAct x → ¬ receivesBeing x)
    : (withoutMatter angel ∧ receivesBeing angel) ∧ (¬ pureAct angel ∧ angel ≠ god) := by
  have divine := Aquinas.MatterAndSubsistence.pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being (essence god) (existence god) receptive potential divineReception actuality purity
  have received := reception _ creature.2
  refine ⟨⟨creature.1,received⟩,fun h => pure _ h received,?_⟩
  intro e
  exact creature.2 (e ▸ divine)


/-- ST I. 50.2, ad 4 The thought experiment of separate whiteness. -/
theorem a_form_unrestricted_by_an_individual_material_bearer_can_still_have_a_determinate_created_nature
    (Kind : Type)
    (whiteness : Kind)
    (unconstrainedByBearer hasNature finiteInBeing : Kind → Prop)
    (supposition : unconstrainedByBearer whiteness ∧ hasNature whiteness)
    (determination : ∀ f, hasNature f → finiteInBeing f)
    : (unconstrainedByBearer whiteness ∧ finiteInBeing whiteness) ∧ ¬ (∀ f, unconstrainedByBearer f → ¬ finiteInBeing f) := by
  have h := determination _ supposition.2
  exact ⟨⟨supposition.1,h⟩,fun rule => rule _ supposition.1 h⟩

/-- ST I. 50.2, ad 4 The Book of Causes and Aquinas’s two explanations. -/
theorem power_to_continue_producing_effects_and_freedom_from_a_material_bearer_give_two_different_lower_comparisons
    (Kind : Type)
    (sun intellect : Kind)
    (receivedPower continuedEffects freeOfMatter : Kind → Prop)
    (cosmology : receivedPower sun ∧ continuedEffects sun)
    (solarBody : ¬ freeOfMatter sun)
    (immaterial : receivedPower intellect ∧ freeOfMatter intellect)
    : (receivedPower sun ∧ receivedPower intellect) ∧ ((continuedEffects sun ∧ ¬ freeOfMatter sun) ∧ ¬ (∀ x, continuedEffects x → freeOfMatter x)) := ⟨⟨cosmology.1,immaterial.1⟩,⟨cosmology.2,solarBody⟩,fun h => solarBody (h _ cosmology.2)⟩

end Aquinas.Prima
