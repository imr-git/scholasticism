import Scholasticism.Lombard.AppropriationArguments
namespace Lombard

/-- I.33.1 §§2–4 explicitly resumes the exception of I.8.8 to identity of haver and had. -/
theorem intrinsic_property_is_real_without_identifying_father_and_son {Person Reality : Type}
    (father son : Person)
    (propertyReality bearerReality : Reality)
    (intrinsic : Prop)
    (hasRelative : Person → Person → Prop)
    (presence : intrinsic)
    (simplicity : intrinsic → propertyReality = bearerReality)
    (kinship : hasRelative father son)
    (distinct : father ≠ son) :
    propertyReality = bearerReality ∧ ¬ (∀ p q, hasRelative p q → p = q) := by
  exact ⟨simplicity presence, personal_having_is_an_exception_to_identity_of_haver_and_had father son hasRelative kinship distinct⟩

/-- I.33.1 §§7–10 and 2 §§3–5. The proper mark determines the hypostasis without factoring through the shared nature. -/
theorem personal_determination_does_not_factor_through_the_common_nature {Person Nature Mark : Type}
    (father son : Person)
    (nature : Person → Nature)
    (mark : Person → Mark)
    (common : nature father = nature son)
    (opposed : mark father ≠ mark son) :
    father ≠ son ∧ ¬ (∃ interpret : Nature → Mark, ∀ p, mark p = interpret (nature p)) := by
  exact ⟨different_personal_properties_require_distinct_bearers father son mark opposed,
    distinguishing_properties_cannot_be_read_off_essence father son nature mark common opposed⟩

/-- I.34.1 §§6–9. Created possessions and intrinsic divine realities refute opposite unrestricted readings of what is God’s. -/
theorem belonging_to_god_has_both_intrinsic_and_created_instances {Thing Reality : Type}
    (creature immanent : Thing)
    (god : Reality)
    (reality : Thing → Reality)
    (belongs intrinsic : Thing → Prop)
    (created : belongs creature)
    (other : reality creature ≠ god)
    (inner : intrinsic immanent)
    (owned : ∀ x, intrinsic x → belongs x)
    (simple : ∀ x, intrinsic x → reality x = god) :
    (¬ (∀ x, belongs x → reality x = god)) ∧ ¬ (∀ x, belongs x → reality x ≠ god) := by
  exact ⟨fun same => other (same creature created),
    fun separated => separated immanent (owned immanent inner) (simple immanent inner)⟩

/-- I.34.3–4. Essential names have the one divine reality although Scripture appropriates them to distinct persons. -/
theorem distinct_appropriations_of_power_and_wisdom_signify_one_perfection {Name Person Reality : Type}
    (power wisdom : Name)
    (father son : Person)
    (god : Reality)
    (denotes : Name → Reality)
    (toPerson : Name → Person)
    (essential : Name → Prop)
    (distinctNames : power ≠ wisdom)
    (mighty : essential power)
    (wise : essential wisdom)
    (simplicity : ∀ n, essential n → denotes n = god)
    (paternal : toPerson power = father)
    (filial : toPerson wisdom = son)
    (persons : father ≠ son) :
    denotes power = denotes wisdom ∧ toPerson power ≠ toPerson wisdom := by
  have shared := essential_names_agree_despite_plurality power wisdom denotes god essential distinctNames mighty wise simplicity
  exact ⟨shared.2, fun same => persons (paternal.symm.trans (same.trans filial))⟩

/-- I.33 c.1. An intrinsic relation of the Father does not determine the common essence and every bearer of that essence. SCTA pll1d33c1-d1e3682. -/
theorem personal_determination_and_essential_inherence_need_not_have_the_same_scope {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (paternal : Person → Prop)
    (common : nature father = nature son)
    (properFather : paternal father)
    (excluded : ¬ paternal son) :
    ¬ (∀ x y, nature x = nature y → paternal x → paternal y) := by
  intro unrestricted
  exact excluded (unrestricted father son common properFather)

/-- I.33 c.1 §9. Reconstruct the objector’s inference separately from Lombard’s determination. SCTA pll1d33c1-d1e3661. -/
theorem the_objection_from_both_properties_requires_one_subject_for_both_relations {Subject : Type}
    (essence : Subject)
    (paternal filial : Subject → Prop)
    (begets : Subject → Subject → Prop)
    (collapse : ∀ x y, paternal x → filial y → begets x y)
    (irreflexive : ∀ x, ¬ begets x x) :
    (paternal essence ∧ filial essence → begets essence essence) ∧ ¬ (paternal essence ∧ filial essence) := by
  have hypothetical : paternal essence ∧ filial essence → begets essence essence := fun both => collapse essence essence both.1 both.2
  exact ⟨hypothetical, fun both => irreflexive essence (hypothetical both)⟩

/-- I.34 c.1 §9. Augustine answers the inference that the Son would be the Father because each is what the other is essentially. SCTA pll1d34c1-d1e3707, pll1d34c1-d1e3710. -/
theorem what_the_father_and_son_are_has_one_answer_without_collapsing_their_personal_relations {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (divine : Nature → Prop)
    (paternal : Person → Prop)
    (one : ∀ p, nature p = deity)
    (essential : divine deity)
    (generation : paternal father)
    (filial : ¬ paternal son) :
    (∀ p, divine (nature p)) ∧ father ≠ son ∧ nature father = nature son := by
  obtain ⟨allDivine, _⟩ := essential_predication_reaches_each_person_through_one_and_the_same_nature deity nature divine one essential
  exact ⟨allDivine, fun eq => filial (eq ▸ generation), (one father).trans (one son).symm⟩

/-- I.34 c.2. Lombard distinguishes the genitive of subjects under divine lordship from the common essence of the persons. SCTA pll1d34c2-d1e3504. -/
theorem the_genitive_of_subject_creatures_does_not_supply_a_rule_for_the_three_persons {Referent : Type}
    (abraham son : Referent)
    (subjectOfLordship sharesDivineNature : Referent → Prop)
    (patriarch : subjectOfLordship abraham)
    (creature : ¬ sharesDivineNature abraham)
    (filial : sharesDivineNature son)
    (uncreated : ¬ subjectOfLordship son) :
    ¬ (∀ x, subjectOfLordship x → sharesDivineNature x) ∧ ¬ (∀ x, sharesDivineNature x → subjectOfLordship x) := by
  exact ⟨fun rule => creature (rule abraham patriarch), fun rule => uncreated (rule son filial)⟩

/-- I.34 c.5 §1. Augustine defends the term homoousion by comparing its sense with the older Johannine saying. SCTA pll1d34c5-d1e3501. -/
theorem a_new_word_can_express_a_previously_attested_meaning {Expression Sense : Type}
    (term verse : Expression)
    (meaning : Expression → Sense)
    (recent : Expression → Prop)
    (newWord : recent term)
    (older : ¬ recent verse)
    (exposition : meaning term = meaning verse) :
    term ≠ verse ∧ (∃ t v, recent t ∧ ¬ recent v ∧ meaning t = meaning v) := by
  exact ⟨fun eq => older (eq ▸ newWord), ⟨term, verse, newWord, older, exposition⟩⟩

/-- I.33 c.1 §§3–4. Lombard expressly recalls the qualification concerning personal having in I.8. SCTA pll1d33c1-d1e3538. -/
theorem intrinsic_perfections_share_one_reality_while_personal_having_remains_an_exception {Person Perfection Reality : Type}
    (father son : Person)
    (hasRelative : Person → Person → Prop)
    (essence : Reality)
    (inDeity : Perfection → Prop)
    (reality : Perfection → Reality)
    (relation : hasRelative father son)
    (distinction : father ≠ son)
    (simplicity : ∀ x, inDeity x → reality x = essence) :
    (∀ x y, inDeity x → inDeity y → reality x = reality y) ∧ ¬ (∀ p q, hasRelative p q → p = q) := by
  exact ⟨fun x y hx hy => (simplicity x hx).trans (simplicity y hy).symm, personal_having_is_an_exception_to_identity_of_haver_and_had father son hasRelative relation distinction⟩

/-- I.33. Hilary distinguishes the revealed confession, the mystery of mode, and progress in a pious inquiry. SCTA pll1d33c2-d1e3504. -/
theorem progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode {Inquirer : Type}
    (reader : Inquirer)
    (knowsBirth comprehendsMode advances : Inquirer → Prop)
    (faith : knowsBirth reader)
    (limit : ¬ comprehendsMode reader)
    (growth : advances reader) :
    (advances reader ∧ knowsBirth reader) ∧ ¬ (∀ p, knowsBirth p → comprehendsMode p) ∧ ¬ (∀ p, advances p → comprehendsMode p) := by
  have revealed := knowing_that_the_son_is_begotten_need_not_comprehend_how reader knowsBirth comprehendsMode faith limit
  exact ⟨⟨growth, faith⟩, revealed, fun all => limit (all reader growth)⟩

/-- I.34. Hilary’s three contextual applications of spirit language in Isaiah, Matthew and Joel. I.2 had included Isaiah 61:1 in a series of testimonies concerning the Holy Spirit. Compare pll1d2c4-d1e3999 for that collection, not as an exclusive referential claim. SCTA pll1d34c1-d1e3551. -/
theorem hilarys_three_applications_of_spirit_language_exclude_one_context_independent_personal_referent {Passage Person : Type}
    (isaiah matthew joel : Passage)
    (father son spirit : Person)
    (hilary : Passage → Person)
    (inSpiritDossier : Passage → Prop)
    (uses : hilary isaiah = father ∧ hilary matthew = son ∧ hilary joel = spirit)
    (persons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (collection : inSpiritDossier isaiah) :
    (isaiah ≠ matthew ∧ matthew ≠ joel ∧ isaiah ≠ joel) ∧ ¬ (∃ p, hilary isaiah = p ∧ hilary matthew = p ∧ hilary joel = p) ∧ ¬ (∀ t, inSpiritDossier t → hilary t = spirit) := by
  have first : hilary isaiah ≠ hilary matthew := fun eq => persons.1 (uses.1.symm.trans (eq.trans uses.2.1))
  have second : hilary matthew ≠ hilary joel := fun eq => persons.2.1 (uses.2.1.symm.trans (eq.trans uses.2.2))
  have third : hilary isaiah ≠ hilary joel := fun eq => persons.2.2 (uses.1.symm.trans (eq.trans uses.2.2))
  refine ⟨⟨fun same => first (congrArg hilary same), fun same => second (congrArg hilary same), fun same => third (congrArg hilary same)⟩, ?_, ?_⟩
  · rintro ⟨p, hi, hm, _⟩
    exact first (hi.trans hm.symm)
  · intro uniform
    exact persons.2.2 (uses.1.symm.trans (uniform isaiah collection))

/-- I.34. Romans 8:9–11 and John 16:15, as interpreted by Hilary and excerpted by Lombard. The same Spirit of the raiser and the raised is intrinsic to the nature of each. SCTA pll1d34c1-d1e3594. -/
theorem hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised {Person Spirit Nature : Type}
    (father son : Person)
    (spirit : Spirit)
    (spiritOf : Person → Spirit)
    (nature : Person → Nature)
    (manifests : Spirit → Nature)
    (ofRaiser : spiritOf father = spirit)
    (ofRaised : spiritOf son = spirit)
    (intrinsicFather : manifests (spiritOf father) = nature father)
    (intrinsicSon : manifests (spiritOf son) = nature son) :
    spiritOf father = spiritOf son ∧ nature father = nature son ∧ (∃ s, manifests s = nature father ∧ manifests s = nature son) := by
  have same := ofRaiser.trans ofRaised.symm
  have one := intrinsicFather.symm.trans ((congrArg manifests same).trans intrinsicSon)
  exact ⟨same, one, ⟨spirit, ofRaiser ▸ intrinsicFather, ofRaised ▸ intrinsicSon⟩⟩

/-- I.34. Hilary reads John 10:30 as unity of nature without personal solitude. The Pauline indwelling is a single indwelling as the two genitives concern the same Spirit. Compare pll1d34c1-d1e3594. SCTA pll1d34c1-d1e3638. -/
theorem one_indwelling_by_the_spirit_is_compatible_with_two_personal_subjects_in_john {Person Spirit Nature Believer : Type}
    (father son : Person)
    (spirit : Spirit)
    (spiritOf : Person → Spirit)
    (nature : Person → Nature)
    (manifests : Spirit → Nature)
    (dwells : Spirit → Believer → Prop)
    (ofRaiser : spiritOf father = spirit)
    (ofRaised : spiritOf son = spirit)
    (intrinsicFather : manifests (spiritOf father) = nature father)
    (intrinsicSon : manifests (spiritOf son) = nature son)
    (plural : ¬ (∃ only, father = only ∧ son = only)) :
    nature father = nature son ∧ father ≠ son ∧ (∀ believer, dwells (spiritOf father) believer ↔ dwells (spiritOf son) believer) ∧ ¬ (∀ x y, nature x = nature y → x = y) := by
  have shared := hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised father son spirit spiritOf nature manifests ofRaiser ofRaised intrinsicFather intrinsicSon
  have persons : father ≠ son := fun eq => plural ⟨son, eq, rfl⟩
  refine ⟨shared.2.1, persons, ?_, fun collapse => persons (collapse father son shared.2.1)⟩
  intro believer
  rw [shared.1]

/-- I.34. Hilary contrasts a bodily form’s exclusive presence in a given place with divine presence wherever the things intrinsic to God manifest him. SCTA pll1d34c1-d1e3686. -/
theorem hilarys_contrast_of_bodily_and_divine_presence_excludes_bodily_circumscription_at_a_place {Place Being : Type}
    (here there : Place)
    (body god : Being)
    (present : Being → Place → Prop)
    (intrinsicManifestation : Place → Prop)
    (apart : here ≠ there)
    (bodyHere : present body here)
    (confined : ∀ x y, present body x → x ≠ y → ¬ present body y)
    (throughHisOwn : ∀ x, intrinsicManifestation x → present god x)
    (everywhere : ∀ x, intrinsicManifestation x) :
    (present body here ∧ ¬ present body there) ∧ (present god here ∧ present god there) ∧ body ≠ god ∧ ¬ (∀ x y, present god x → x ≠ y → ¬ present god y) := by
  have absent := confined here there bodyHere apart
  have first := throughHisOwn here (everywhere here)
  have second := throughHisOwn there (everywhere there)
  exact ⟨⟨bodyHere, absent⟩, ⟨first, second⟩, fun eq => absent (eq ▸ second), fun restriction => restriction here there first apart second⟩

/-- I.34. A worked application of Lombard’s rule to consider the respect of a likeness when reading mirror, splendor, impress, and figure. The earlier perfect-image case supplies the positive divine relation. SCTA pll1d34c5-d1e3532. -/
theorem an_image_can_express_the_sons_relation_without_importing_the_material_conditions_of_a_mirror {Person Nature Example : Type}
    (son father : Person)
    (mirror divineImage : Example)
    (imageOf : Person → Person → Prop)
    (nature : Person → Nature)
    (represents usesMaterial : Example → Prop)
    (image : imageOf son father)
    (other : ∀ x, ¬ imageOf x x)
    (perfect : ∀ x y, imageOf x y → nature x = nature y)
    (mirrorExample : represents mirror ∧ usesMaterial mirror)
    (divineExample : represents divineImage ∧ ¬ usesMaterial divineImage) :
    (son ≠ father ∧ nature son = nature father) ∧ mirror ≠ divineImage ∧ ¬ (∀ e, represents e → usesMaterial e) := by
  have positive := being_someones_image_presupposes_a_distinction_from_the_original_it_manifests son father imageOf nature image other perfect
  exact ⟨positive, fun eq => divineExample.2 (eq ▸ mirrorExample.2), fun bodily => divineExample.2 (bodily divineImage divineExample.1)⟩

/-- I.34. Lombard expressly recalls the earlier classification of divine names when directing the interpretation of mirror, radiance, character and figure. A perfect image permits identity of nature and personal distinction; its likeness does not require a material medium. SCTA pll1d34c5-d1e3532. -/
theorem the_image_names_the_sons_relation_while_essential_wisdom_belongs_equally_to_the_original {Person Nature Example : Type}
    (father son : Person)
    (mirror divineImage : Example)
    (nature : Person → Nature)
    (proper : Person → Prop)
    (wise : Nature → Prop)
    (imageOf : Person → Person → Prop)
    (represents usesMaterial : Example → Prop)
    (likeness : imageOf son father)
    (other : ∀ p, ¬ imageOf p p)
    (perfect : ∀ p q, imageOf p q → nature p = nature q)
    (glass : represents mirror ∧ usesMaterial mirror)
    (divineReading : represents divineImage ∧ ¬ usesMaterial divineImage)
    (sonship : proper son)
    (unique : ∀ p, proper p → p = son)
    (wisdom : wise (nature son)) :
    (imageOf son father ∧ nature son = nature father) ∧ (wise (nature son) ∧ wise (nature father)) ∧ (proper son ∧ ¬ proper father) ∧ ¬ (∀ e, represents e → usesMaterial e) := by
  have reading := an_image_can_express_the_sons_relation_without_importing_the_material_conditions_of_a_mirror son father mirror divineImage imageOf nature represents usesMaterial likeness other perfect glass divineReading
  have names := the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer father son nature proper wise reading.1.2 sonship unique (Ne.symm reading.1.1) wisdom
  exact ⟨⟨likeness, reading.1.2⟩, names.2.1, names.1, reading.2.2⟩

/-- I.33. Hilary couples an already determinate baptismal formula with disagreement about its sense. This can require an exposition of its terms while an unauthorized addition to the confession remains excluded. SCTA pll1d33c1-d1e3643. -/
theorem the_certainty_of_a_received_confession_and_a_dispute_over_its_meaning_can_call_for_explanation_without_an_added_article {Statement : Type}
    (baptism exposition addition : Statement)
    (passedOn expounds authorized addsArticle : Statement → Prop)
    (confession : passedOn baptism)
    (teaching : expounds exposition)
    (clarification : ∀ s, expounds s → authorized s ∧ ¬ addsArticle s)
    (newArticle : addsArticle addition)
    (limit : ∀ s, addsArticle s → ¬ authorized s) :
    (passedOn baptism ∧ authorized exposition ∧ ¬ addsArticle exposition) ∧ ¬ authorized addition ∧ exposition ≠ addition ∧ ¬ (∀ s, expounds s → addsArticle s) := by
  have reading := clarification exposition teaching
  have excluded := limit addition newArticle
  exact ⟨⟨confession, reading.1, reading.2⟩, excluded, (fun same => reading.2 (same ▸ newArticle)), fun all => reading.2 (all exposition teaching)⟩

/-- I.33. Hilarys distinction between received teaching and comprehension leaves room for correction of an interpretation. Lombard later invokes Hilary again when explaining the limits of inquiry into generation. SCTA pll1d33c1-d1e3643. -/
theorem a_limit_on_comprehending_the_mode_of_generation_is_compatible_with_refuting_an_inadequate_reading {Inquirer : Type}
    (reader : Inquirer)
    (knowsBirth comprehendsMode advances rejectsMistake : Inquirer → Prop)
    (faith : knowsBirth reader)
    (limit : ¬ comprehendsMode reader)
    (growth : advances reader)
    (correction : rejectsMistake reader) :
    (advances reader ∧ knowsBirth reader ∧ rejectsMistake reader) ∧ ¬ (∀ r, rejectsMistake r → comprehendsMode r) ∧ ¬ (∀ r, knowsBirth r → comprehendsMode r) := by
  have bounded := progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode reader knowsBirth comprehendsMode advances faith limit growth
  exact ⟨⟨bounded.1.1, bounded.1.2, correction⟩, (fun all => limit (all reader correction)), bounded.2.1⟩

/-- I.34. At the opening the direct predications are granted. Lombard tests the further move of substituting the two co-referential names in genitive constructions. The difference of their relations makes the proposed substitution fail in both directions. See also pll1d34c2-d1e3504. SCTA pll1d34c2-d1e3501. -/
theorem the_same_divine_referent_does_not_license_exchanging_god_and_essence_inside_the_two_genitives {Expression Reality Bearer : Type}
    (god essence : Expression)
    (ref : Expression → Reality)
    (abraham son : Bearer)
    (subjectOfLordship sharesDivineNature : Bearer → Prop)
    (genitive : Expression → Bearer → Prop)
    (same : ref god = ref essence)
    (patriarch : subjectOfLordship abraham)
    (creature : ¬ sharesDivineNature abraham)
    (filial : sharesDivineNature son)
    (uncreated : ¬ subjectOfLordship son)
    (governed : ∀ p, genitive god p ↔ subjectOfLordship p)
    (essential : ∀ p, genitive essence p ↔ sharesDivineNature p) :
    ref god = ref essence ∧ (¬ (∀ p, genitive god p → genitive essence p) ∧ ¬ (∀ p, genitive essence p → genitive god p)) ∧ ¬ (∀ x y, ref x = ref y → (∀ p, genitive x p ↔ genitive y p)) := by
  have distinctions := the_genitive_of_subject_creatures_does_not_supply_a_rule_for_the_three_persons abraham son subjectOfLordship sharesDivineNature patriarch creature filial uncreated
  have outward : ¬ (∀ p, genitive god p → genitive essence p) := by
    intro transfer
    exact distinctions.1 fun p h => (essential p).1 (transfer p ((governed p).2 h))
  have inward : ¬ (∀ p, genitive essence p → genitive god p) := by
    intro transfer
    exact distinctions.2 fun p h => (governed p).1 (transfer p ((essential p).2 h))
  exact ⟨same,⟨outward,inward⟩,fun substitute => outward fun p => (substitute god essence same p).1⟩

/-- I.34. Exodus 3:6 names the God of the patriarchs. Judith 9:17 in the medieval Latin calls the addressee Lord of all creation. Lombard uses God of every creature. The title in the second example changes although the domain of creaturely lordship is preserved. SCTA pll1d34c2-d1e3504. -/
theorem judiths_address_to_the_lord_of_all_creation_supports_the_masters_creaturely_genitive_under_a_different_title {Witness Title Object Domain : Type}
    (judith master : Witness)
    (lord god : Title)
    (head : Witness → Title)
    (addressee : Title → Object)
    (covers : Witness → Domain → Prop)
    (creature : Domain → Prop)
    (judithTitle : head judith = lord)
    (mastersTitle : head master = god)
    (terms : lord ≠ god)
    (reference : addressee lord = addressee god)
    (judithScope : ∀ p, covers judith p ↔ creature p)
    (mastersScope : ∀ p, covers master p ↔ creature p) :
    (head judith ≠ head master ∧ addressee (head judith) = addressee (head master)) ∧ (∀ p, covers judith p ↔ covers master p) ∧ ¬ (∀ x y, (∀ p, covers x p ↔ covers y p) → head x = head y) := by
  have wording : head judith ≠ head master := fun e => terms (judithTitle.symm.trans (e.trans mastersTitle))
  have sameAddress : addressee (head judith) = addressee (head master) := by
    rw [judithTitle,mastersTitle]
    exact reference
  have sameScope := fun p => (judithScope p).trans (mastersScope p).symm
  exact ⟨⟨wording,sameAddress⟩,sameScope,fun identical => wording (identical judith master sameScope)⟩

/-- I.33. The eternal property and the simplicity of its bearer. SCTA pll1d33c1-d1e3504. -/
theorem simplicity_identifies_the_reality_of_an_intrinsic_property_without_distributing_its_personal_determination {Person Property Reality : Type}
    (father son : Person)
    (paternity : Property)
    (nature : Person → Reality)
    (signifies : Property → Reality)
    (inheres : Property → Person → Prop)
    (within : Reality → Person → Prop)
    (present : inheres paternity father)
    (itself : ∀ p, within (nature p) p)
    (inside : ∀ r p, inheres r p → within (signifies r) p)
    (simple : ∀ p x y, within x p → within y p → x = y)
    (proper : ∀ p, inheres paternity p → p = father)
    (other : son ≠ father)
    (one : nature father = nature son) :
    (signifies paternity = nature son ∧ ¬ inheres paternity son) ∧ ¬ (∀ r p, signifies r = nature p → inheres r p) := by
  have same : ∀ r p, inheres r p → signifies r = nature p := fun r p h => simple p _ _ (inside r p h) (itself p)
  have prior := intrinsic_relation_determines_its_personal_bearer father son paternity nature signifies inheres present same proper other
  have reality := prior.1.trans one
  exact ⟨⟨reality,prior.2⟩,fun rule => prior.2 (rule paternity son reality)⟩

/-- I.33. How Hilary reads the works, the honor and the sending. SCTA pll1d33c1-d1e3555. -/
theorem hilarys_account_of_the_shared_works_and_the_sending_retains_a_distinction_within_the_same_nature {Person Work Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (does : Person → Work → Prop)
    (honoredLike sentBy : Person → Person → Prop)
    (works : ∀ w, does son w ↔ does father w)
    (honor : honoredLike son father)
    (witness : ∀ p q, (∀ w, does p w ↔ does q w) → honoredLike p q → nature p = nature q)
    (sending : sentBy son father)
    (irreflexive : ∀ p, ¬ sentBy p p) :
    (nature son = nature father ∧ son ≠ father) ∧ ¬ (∀ p q, nature p = nature q → (∀ r, sentBy p r ↔ sentBy q r)) := by
  have shared := witness son father works honor
  have diff : son ≠ father := fun eq => irreflexive father (eq ▸ sending)
  exact ⟨⟨shared,diff⟩,fun all => irreflexive father ((all son father shared father).1 sending)⟩

/-- I.33. Being in the nature from which one is born. SCTA pll1d33c1-d1e3555. -/
theorem the_nature_shared_by_birth_and_the_reality_of_the_birth_itself_require_different_premises {Person Reality : Type}
    (father son : Person)
    (other : Reality)
    (nature : Person → Reality)
    (intrinsicReading : Reality → Prop)
    (birth : nature son = nature father)
    (different : other ≠ nature son)
    (simplicity : ∀ x, intrinsicReading x → x = nature son)
    (received : intrinsicReading (nature son)) :
    (∃ x y, x = nature father ∧ y ≠ nature father) ∧ (intrinsicReading (nature father) ∧ ¬ intrinsicReading other) ∧ (∀ x, intrinsicReading x → x = nature father) := by
  have differentFather : other ≠ nature father := fun eq => different (eq.trans birth.symm)
  exact ⟨⟨nature son,other,birth,differentFather⟩,⟨birth ▸ received,fun h => different (simplicity other h)⟩,fun x h => (simplicity x h).trans birth⟩

/-- I.33. Hilary’s three affirmations about the Father’s gift. SCTA pll1d33c1-d1e3576. -/
theorem hilarys_three_affirmations_about_the_only_begotten_exclude_an_adoptive_reading_without_equating_every_predicate {Person : Type}
    (given adoptedChild : Person)
    (onlyBegotten naturalSon sonTitle adopted : Person → Prop)
    (gift : onlyBegotten given)
    (natural : ∀ p, onlyBegotten p → naturalSon p)
    (calledNatural : ∀ p, naturalSon p → sonTitle p)
    (distinctKinds : ∀ p, naturalSon p → ¬ adopted p)
    (byAdoption : adopted adoptedChild)
    (calledAdopted : ∀ p, adopted p → sonTitle p) :
    (naturalSon given ∧ sonTitle given ∧ ¬ adopted given) ∧ (sonTitle adoptedChild ∧ ¬ naturalSon adoptedChild) ∧ ¬ (∀ p, sonTitle p ↔ naturalSon p) := by
  have own := natural given gift
  have titled := calledAdopted adoptedChild byAdoption
  have excludes : ¬ naturalSon adoptedChild := fun h => distinctKinds adoptedChild h byAdoption
  exact ⟨⟨own,calledNatural given own,distinctKinds given own⟩,⟨titled,excludes⟩,fun all => excludes ((all adoptedChild).1 titled)⟩

/-- I.33. The Father’s hand and the Son’s hand. SCTA pll1d33c1-d1e3590. -/
theorem the_hand_that_receives_and_the_hand_that_gives_have_the_same_protective_power_without_reversing_the_gift {Person Sheep : Type}
    (father son : Person)
    (flock : Sheep → Prop)
    (snatched : Person → Sheep → Prop)
    (gives : Person → Person → Prop)
    (fatherKeeps : ∀ x, flock x → ¬ snatched father x)
    (samePower : ∀ x, flock x → (snatched son x ↔ snatched father x))
    (gift : gives father son)
    (origin : ¬ gives son father) :
    (∀ x, flock x → ¬ snatched son x ∧ ¬ snatched father x) ∧ ¬ (∀ p q, (∀ x, flock x → (snatched p x ↔ snatched q x)) → gives q p → gives p q) := by
  exact ⟨fun x h => ⟨fun lost => fatherKeeps x h ((samePower x h).1 lost),fatherKeeps x h⟩,fun reverse => origin (reverse son father samePower gift)⟩

/-- I.33. The limit on inquiry and the possibility of progress. SCTA pll1d33c2-d1e3537. -/
theorem each_further_step_in_an_inquiry_into_the_infinite_leaves_room_for_a_genuine_advance_without_conferring_comprehension {Stage : Type}
    (reader : Stage)
    (knowsBirth full advances : Stage → Prop)
    (learnsBeyond : Stage → Stage → Prop)
    (faith : knowsBirth reader)
    (advance : advances reader)
    (further : ∀ v, ∃ w, learnsBeyond w v)
    (exhaustion : ∀ v, full v → (∀ w, ¬ learnsBeyond w v)) :
    (knowsBirth reader ∧ advances reader ∧ ¬ full reader) ∧ ¬ (∃ v, full v) ∧ ¬ (∀ v, advances v → full v) := by
  have limit : ∀ v, ¬ full v := by
    intro v h
    obtain ⟨w,more⟩ := further v
    exact exhaustion v h w more
  have prior := progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode reader knowsBirth full advances faith (limit reader) advance
  exact ⟨⟨prior.1.2,prior.1.1,limit reader⟩,fun ⟨v,h⟩ => limit v h,prior.2.2⟩

/-- I.33. What Augustine says is a name of substance. SCTA pll1d33c2-d1e3585. -/
theorem a_relative_name_for_the_father_can_have_the_same_real_ground_as_an_essential_name_with_a_different_range_of_application {Person Name Reality : Type}
    (father son : Person)
    (deity fatherhood : Name)
    (nature : Person → Reality)
    (signifies : Name → Reality)
    (applies : Name → Person → Prop)
    (common : nature father = nature son)
    (substance : ∀ p, applies deity p ↔ nature p = nature father)
    (relative : applies fatherhood father ∧ ¬ applies fatherhood son)
    (essential : signifies deity = nature father)
    (intrinsic : signifies fatherhood = nature father) :
    (signifies fatherhood = signifies deity ∧ fatherhood ≠ deity) ∧ (applies deity son ∧ ¬ applies fatherhood son) ∧ ¬ (∀ n m, signifies n = signifies m → (∀ p, applies n p ↔ applies m p)) ∧ ¬ (∀ p q, nature p = nature q → applies fatherhood p → applies fatherhood q) := by
  have proper := personal_determination_and_essential_inherence_need_not_have_the_same_scope father son nature (applies fatherhood) common relative.1 relative.2
  have shared := intrinsic.trans essential.symm
  have divine := (substance son).2 common.symm
  have terms : fatherhood ≠ deity := fun eq => relative.2 (eq.symm ▸ divine)
  exact ⟨⟨shared,terms⟩,⟨divine,relative.2⟩,(fun all => relative.2 ((all fatherhood deity shared son).2 divine)),proper⟩

/-- I.33. Two answers to what the Father is in the argument about the Word. SCTA pll1d33c2-d1e3596. -/
theorem the_property_of_the_word_shares_the_essential_reality_of_the_father_while_determining_the_son_personally {Person Nature : Type}
    (father son : Person)
    (reality : Nature)
    (bearer : Person)
    (nature : Person → Nature)
    (word : Person → Prop)
    (wise : Nature → Prop)
    (common : nature son = nature father)
    (sonship : word son)
    (onlySon : ∀ p, word p → p = son)
    (different : father ≠ son)
    (wisdom : wise (nature son))
    (intrinsic : reality = nature son)
    (personal : word bearer) :
    (reality = nature father ∧ bearer ≠ father) ∧ (wise (nature father) ∧ wise (nature son)) ∧ ¬ word father ∧ ¬ (∀ p, reality = nature p → word p) := by
  have prior := the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer father son nature word wise common sonship onlySon different wisdom
  have shared := intrinsic.trans common
  have distinctBearer : bearer ≠ father := fun eq => prior.1.2 (eq ▸ personal)
  exact ⟨⟨shared,distinctBearer⟩,⟨prior.2.1.2,prior.2.1.1⟩,prior.1.2,fun all => prior.1.2 (all father shared)⟩

/-- I.33. The whole nature in a particular hypostasis. SCTA pll1d33c1-d1e3682. -/
theorem sharing_the_whole_divine_nature_does_not_distribute_the_personal_union_or_the_two_relations_of_origin {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (incarnate paternal filial : Person → Prop)
    (shared : nature father = nature son)
    (union : incarnate son ∧ ¬ incarnate father)
    (paternity : paternal father ∧ ¬ paternal son)
    (filiation : filial son ∧ ¬ filial father) :
    (¬ (∀ p q, nature p = nature q → incarnate p → incarnate q)) ∧ ¬ (∀ p q, nature p = nature q → paternal p → paternal q) ∧ ¬ (∀ p q, nature p = nature q → filial p → filial q) := by
  have fatherOnly := personal_determination_and_essential_inherence_need_not_have_the_same_scope father son nature paternal shared paternity.1 paternity.2
  exact ⟨fun all => union.2 (all son father shared.symm union.1),fatherOnly,fun all => filiation.2 (all son father shared.symm filiation.1)⟩

/-- I.34. The opening dilemma about one nature and two persons. SCTA pll1d34c1-d1e3501. -/
theorem self_generation_follows_from_identifying_the_persons_but_does_not_follow_from_their_one_nature {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (paternal filial : Person → Prop)
    (begets : Person → Person → Prop)
    (pat : paternal father)
    (born : filial son)
    (linking : ∀ p q, paternal p → filial q → begets p q)
    (irreflexive : ∀ p, ¬ begets p p)
    (shared : nature father = nature son) :
    (begets father son ∧ father ≠ son ∧ nature father = nature son) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have prior := the_objection_from_both_properties_requires_one_subject_for_both_relations father paternal filial begets linking irreflexive
  have subjects : father ≠ son := fun eq => prior.2 ⟨pat,eq.symm ▸ born⟩
  exact ⟨⟨linking father son pat born,subjects,shared⟩,fun all => subjects (all father son shared)⟩

/-- I.34. The opponents’ interpretation of a thing of nature. SCTA pll1d34c1-d1e3506. -/
theorem the_opponents_reading_of_a_thing_of_nature_requires_a_universal_distinction_that_the_creaturely_examples_cannot_supply {Thing Reality : Type}
    (created spirit : Thing)
    (god : Reality)
    (reality : Thing → Reality)
    (belongs intrinsic : Thing → Prop)
    (possession : belongs created)
    (externalReality : reality created ≠ god)
    (internal : intrinsic spirit)
    (inward : ∀ x, intrinsic x → belongs x)
    (simple : ∀ x, intrinsic x → reality x = god) :
    (∃ x y, belongs x ∧ belongs y ∧ reality x ≠ god ∧ reality y = god) ∧ ¬ (∀ x, belongs x → reality x ≠ god) ∧ ¬ (∀ x, belongs x → reality x = god) := by
  have prior := belonging_to_god_has_both_intrinsic_and_created_instances created spirit god reality belongs intrinsic possession externalReality internal inward simple
  exact ⟨⟨created,spirit,possession,inward spirit internal,externalReality,simple spirit internal⟩,prior.2,prior.1⟩

/-- I.34. The genitive in Hilary’s explanation of indwelling. SCTA pll1d34c1-d1e3638. -/
theorem the_spirit_identified_by_the_two_genitives_can_manifest_the_very_nature_common_to_the_giver_and_the_raised {Person Spirit Nature Believer : Type}
    (father son : Person)
    (spirit : Spirit)
    (believer : Believer)
    (ofPerson : Person → Spirit)
    (nature : Person → Nature)
    (manifests : Spirit → Nature)
    (present : Nature → Believer → Prop)
    (ofFather : ofPerson father = spirit)
    (ofSon : ofPerson son = spirit)
    (first : manifests (ofPerson father) = nature father)
    (second : manifests (ofPerson son) = nature son)
    (indwells : present (manifests spirit) believer)
    (other : father ≠ son) :
    (manifests spirit = nature father ∧ manifests spirit = nature son) ∧ (present (nature father) believer ∧ present (nature son) believer) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have prior := hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised father son spirit ofPerson nature manifests ofFather ofSon first second
  have pat : manifests spirit = nature father := ofFather ▸ first
  have fil := pat.trans prior.2.1
  exact ⟨⟨pat,fil⟩,⟨pat ▸ indwells,fil ▸ indwells⟩,fun all => other (all father son prior.2.1)⟩

/-- I.34. What the argument for supreme goodness requires. SCTA pll1d34c3-d1e3501. -/
theorem the_three_perfections_yield_the_supreme_good_under_the_masters_account_of_their_joint_fullness {Subject Perfection : Type}
    (god : Subject)
    (power wisdom goodness : Perfection)
    (required : Perfection → Prop)
    (full : Subject → Perfection → Prop)
    (supreme : Subject → Prop)
    (cases : ∀ v, required v → v = power ∨ v = wisdom ∨ v = goodness)
    (three : full god power ∧ full god wisdom ∧ full god goodness)
    (account : ∀ p, supreme p ↔ (∀ v, required v → full p v)) :
    supreme god ∧ (∀ p v, required v → ¬ full p v → ¬ supreme p) := by
  have all : ∀ v, required v → full god v := by
    intro v h
    rcases cases v h with rfl | rfl | rfl
    · exact three.1
    · exact three.2.1
    · exact three.2.2
  exact ⟨(account god).2 all,fun p v req absent highest => absent ((account p).1 highest v req)⟩

/-- I.34. Why the Father is called powerful and the Son wise. SCTA pll1d34c4-d1e3501. -/
theorem the_corrections_for_aging_and_inexperience_leave_the_whole_power_and_wisdom_of_both_persons_intact {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (mighty wise : Nature → Prop)
    (ageDefect youthDefect : Person → Prop)
    (one : nature father = nature son)
    (strength : mighty (nature father))
    (knowledge : wise (nature son))
    (powerLoss : ∀ p, ageDefect p → ¬ mighty (nature p))
    (immature : ∀ p, youthDefect p → ¬ wise (nature p))
    (other : father ≠ son) :
    (¬ ageDefect father ∧ ¬ youthDefect son) ∧ (mighty (nature son) ∧ wise (nature father)) ∧ ¬ (∀ p, mighty (nature p) → p = father) ∧ ¬ (∀ p, wise (nature p) → p = son) := by
  have transmitted := appropriation_leaves_common_perfections_entire father son nature mighty wise one strength knowledge
  exact ⟨⟨fun h => powerLoss father h strength,fun h => immature son h knowledge⟩,transmitted,(fun only => other (only son transmitted.1).symm),fun only => other (only father transmitted.2)⟩

/-- I.34. The Spirit’s goodness and the fear of cruelty. SCTA pll1d34c4-d1e3513. -/
theorem calling_the_spirit_good_corrects_the_fear_of_cruelty_without_giving_him_more_goodness_than_the_other_persons {Person Degree : Type}
    (father son spirit : Person)
    (goodness : Person → Degree)
    (gentle cruel : Person → Prop)
    (full : Degree)
    (better : Degree → Degree → Prop)
    (one : ∀ p, goodness p = full)
    (kind : ∀ p, goodness p = full → gentle p)
    (exclusion : ∀ p, gentle p → ¬ cruel p)
    (strict : ∀ v, ¬ better v v)
    (persons : father ≠ spirit) :
    (gentle spirit ∧ ¬ cruel spirit) ∧ (goodness son = goodness spirit ∧ ¬ better (goodness spirit) (goodness father)) ∧ ¬ (∀ p, p ≠ spirit → better (goodness spirit) (goodness p)) := by
  have mild := kind spirit (one spirit)
  have no : ¬ better (goodness spirit) (goodness father) := by
    rw [one spirit,one father]
    exact strict full
  exact ⟨⟨mild,exclusion spirit mild⟩,⟨(one son).trans (one spirit).symm,no⟩,fun all => no (all father persons)⟩

/-- I.34. The qualifying word in Paul’s warning about new expressions. SCTA pll1d34c5-d1e3501. -/
theorem the_new_commandment_and_the_old_sense_of_the_nicene_term_exclude_a_prohibition_of_all_new_expressions {Expression Sense : Type}
    (nicene verse injunction : Expression)
    (meaning : Expression → Sense)
    (recent profane allowed : Expression → Prop)
    (wording : recent nicene)
    (older : ¬ recent verse)
    (content : meaning nicene = meaning verse)
    (commandNew : recent injunction)
    (commandGood : ¬ profane injunction)
    (faithful : ¬ profane verse)
    (respects : ∀ x y, meaning x = meaning y → (profane x ↔ profane y))
    (rule : ∀ x, recent x → ¬ profane x → allowed x) :
    (nicene ≠ verse ∧ allowed nicene) ∧ (recent injunction ∧ allowed injunction) ∧ ¬ (∀ e, recent e → profane e) := by
  have prior := a_new_word_can_express_a_previously_attested_meaning nicene verse meaning recent wording older content
  have clean : ¬ profane nicene := fun h => faithful ((respects nicene verse content).1 h)
  exact ⟨⟨prior.1,rule nicene wording clean⟩,⟨commandNew,rule injunction commandNew commandGood⟩,fun all => commandGood (all injunction commandNew)⟩

/-- I.34. A shared witness after the two councils are invoked. SCTA pll1d34c5-d1e3501. -/
theorem a_scriptural_witness_accepted_by_both_parties_supplies_common_ground_when_their_conciliar_appeals_differ {Party Witness Claim : Type}
    (first second : Party)
    (nicaea rimini verse : Witness)
    (confession : Claim)
    (accepts : Party → Witness → Prop)
    (supports : Witness → Claim → Prop)
    (firstCouncil : accepts first nicaea ∧ ¬ accepts second nicaea)
    (secondCouncil : accepts second rimini ∧ ¬ accepts first rimini)
    (both : accepts first verse ∧ accepts second verse)
    (testimony : supports verse confession) :
    (∃ w, accepts first w ∧ accepts second w ∧ supports w confession) ∧ (¬ (accepts first nicaea ∧ accepts second nicaea) ∧ ¬ (accepts first rimini ∧ accepts second rimini)) ∧ ¬ (∀ w, accepts first w → accepts second w) := by
  exact ⟨⟨verse,both.1,both.2,testimony⟩,⟨fun h => firstCouncil.2 h.2,fun h => secondCouncil.2 h.1⟩,fun all => firstCouncil.2 (all nicaea firstCouncil.1)⟩

end Lombard
