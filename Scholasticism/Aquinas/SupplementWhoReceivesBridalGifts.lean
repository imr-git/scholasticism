import Scholasticism.Aquinas.SupplementEndowmentsAndActsOfBeatitude

import Scholasticism.Aquinas.TertiaConception
import Scholasticism.Aquinas.HeadAndMembers

namespace Aquinas.Supplement

/-- ST Suppl. 95.3, arg. 1 Philippians 3.21. -/
theorem conformity_to_christ_would_transfer_the_bridal_title_only_if_it_preserved_the_manner_of_possession
    (Person : Type)
    (christ saint : Person)
    (possessesDowry : Person → Prop)
    (conforms : Person → Person → Prop)
    (saintGift : possessesDowry saint)
    (promise : conforms saint christ)
    (transfer : ∀ x y, conforms x y → possessesDowry x → possessesDowry y)
    : possessesDowry christ := transfer _ _ promise saintGift

/-- ST Suppl. 95.3, arg. 2 The tabernacle and the assumed humanity. -/
theorem the_marriage_metaphor_for_the_hypostatic_union_yields_a_dowry_only_if_it_includes_the_bridal_role
    (union brideRole endowed : Prop)
    (incarnation : union)
    (analogy : union → brideRole)
    (gift : brideRole → endowed)
    : endowed := gift (analogy incarnation)

/-- ST Suppl. 95.3, arg. 3 Tyconius and the voice of the whole Christ. -/
theorem the_voice_of_the_bride_implies_bridehood_of_the_speaker_only_on_an_unrestricted_rule_of_predication
    (Person : Type)
    (christ : Person)
    (speaksAsBride bride endowed : Person → Prop)
    (scripture : speaksAsBride christ)
    (literal : ∀ p, speaksAsBride p → bride p)
    (dowry : ∀ p, bride p → endowed p)
    : endowed christ := dowry _ (literal _ scripture)

/-- ST Suppl. 95.3, arg. 4 First Corinthians 12.27. -/
theorem including_christ_among_members_supports_the_dowry_only_if_member_is_used_with_the_same_scope
    (Person : Type)
    (christ : Person)
    (member bridalMember endowed : Person → Prop)
    (gloss : member christ)
    (sameScope : ∀ p, member p → bridalMember p)
    (transfer : ∀ p, bridalMember p → endowed p)
    : endowed christ := transfer _ (sameScope _ gloss)

/-- ST Suppl. 95.3, arg. 5 Christ’s perfections. -/
theorem possessing_vision_enjoyment_and_delight_confers_the_name_only_if_the_underlying_perfections_suffice
    (Person : Type)
    (christ : Person)
    (sees enjoys delights dowered : Person → Prop)
    (qualities : sees christ ∧ enjoys christ ∧ delights christ)
    (sufficiency : ∀ p, sees p → enjoys p → delights p → dowered p)
    : dowered christ := sufficiency _ qualities.1 qualities.2.1 qualities.2.2

/-- ST Suppl. 95.3, s. c. 1 John 3.29 and the one personal subject. -/
theorem the_strict_bridal_title_requires_a_person_other_than_the_bridegroom
    (Person : Type)
    (groom subject : Person)
    (bridal : Person → Prop)
    (unity : subject = groom)
    (distinction : ∀ p, bridal p → p ≠ groom)
    : ¬ bridal subject := fun h => distinction _ h unity

/-- ST Suppl. 95.3, s. c. 2 The one who bestows the endowments. -/
theorem the_same_person_cannot_be_both_roles_under_an_exclusive_donor_recipient_rule
    (Person : Type)
    (christ : Person)
    (gives receives : Person → Prop)
    (donor : gives christ)
    (roles : ∀ p, gives p → ¬ receives p)
    : ¬ receives christ := roles _ donor

/-- ST Suppl. 95.3, co. The three unions and three conditions. -/
theorem each_of_the_three_required_conditions_for_a_strict_dowry_fails_in_the_hypostatic_union_under_the_authors_criteria
    (strict sameSpecies twoPersons formerlyApart : Prop)
    (requirements : strict → sameSpecies ∧ twoPersons ∧ formerlyApart)
    (nature : ¬ sameSpecies)
    (person : ¬ twoPersons)
    (timing : ¬ formerlyApart)
    : ((strict → sameSpecies) ∧ ¬ sameSpecies) ∧ ((strict → twoPersons) ∧ ¬ twoPersons) ∧ ((strict → formerlyApart) ∧ ¬ formerlyApart) ∧ ¬ strict := ⟨⟨fun h => (requirements h).1,nature⟩,⟨fun h => (requirements h).2.1,person⟩,⟨fun h => (requirements h).2.2,timing⟩,fun h => person (requirements h).2.1⟩

/-- ST Suppl. 95.3, co. The temporal condition independently tested. -/
theorem the_earlier_proof_of_immediate_personal_assumption_rules_out_the_previous_independent_bride_supposed_by_this_analogy
    (Kind : Type)
    (first : Kind)
    (assumed independent : Kind → Prop)
    (proposedBride : Prop)
    (incarnation : assumed first)
    (unity : ∀ t, assumed t → ¬ independent t)
    (prior : proposedBride → independent first)
    : ¬ proposedBride := fun h => Aquinas.Tertia.the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person _ _ _ _ incarnation unity (prior h)

/-- ST Suppl. 95.3, ad 1 A likeness in the thing possessed. -/
theorem the_same_perfection_can_belong_to_two_subjects_under_different_titles
    (Person : Type)
    (saint christ : Person)
    (perfection bridalGift : Person → Prop)
    (qualities : perfection saint ∧ perfection christ)
    (modes : bridalGift saint ∧ ¬ bridalGift christ)
    : ¬ (∀ p, perfection p → bridalGift p) ∧ saint ≠ christ := ⟨fun h => modes.2 (h _ qualities.2),fun h => modes.2 (h ▸ modes.1)⟩

/-- ST Suppl. 95.3, ad 2 Inseparability in the scriptural comparison. -/
theorem a_figurative_bridal_act_can_be_present_without_the_personal_distinction_required_for_the_strict_role
    (inseparable ordered twoPersons strict : Prop)
    (union : inseparable ∧ ordered)
    (unity : ¬ twoPersons)
    (requirement : strict → twoPersons)
    : (inseparable ∧ ordered) ∧ ¬ strict := ⟨union,fun h => unity (requirement h)⟩

/-- ST Suppl. 95.3, ad 3 Assuming the voice of the bride. -/
theorem speaking_for_the_church_does_not_transfer_ownership_of_her_gift_to_the_one_who_speaks
    (Person : Type)
    (christ church : Person)
    (speaksFor : Person → Person → Prop)
    (endowed : Person → Prop)
    (voice : speaksFor christ church)
    (roles : endowed church ∧ ¬ endowed christ)
    : (∃ p, speaksFor christ p ∧ endowed p) ∧ ¬ endowed christ := ⟨⟨church,voice,roles.1⟩,roles.2⟩

/-- ST Suppl. 95.3, ad 4 The two extensions of Church. -/
theorem membership_in_the_community_counting_head_and_body_need_not_mean_membership_in_the_bridal_body_alone
    (Person : Type)
    (christ : Person)
    (wide bridal : Person → Prop)
    (head : wide christ ∧ ¬ bridal christ)
    : ¬ (∀ p, wide p → bridal p) := fun h => head.2 (h _ head.1)

/-- ST Suppl. 95.3, ad 5 The fallacy of accident. -/
theorem the_inference_from_possessing_an_endowed_perfection_to_possessing_it_as_dowry_changes_the_respect_of_predication
    (Person : Type)
    (saint christ : Person)
    (perfection bridalGift : Person → Prop)
    (realities : perfection saint ∧ perfection christ)
    (titles : bridalGift saint ∧ ¬ bridalGift christ)
    : ¬ (∀ p, perfection p → bridalGift p) := (the_same_perfection_can_belong_to_two_subjects_under_different_titles _ _ _ _ _ realities titles).1

/-- ST Suppl. 95.4, arg. 1 The single dove in the Song. -/
theorem a_single_ecclesial_community_gives_the_dowry_to_angels_only_if_all_members_are_members_in_the_bridal_respect
    (Person : Type)
    (angel : Person)
    (ecclesial bridal endowed : Person → Prop)
    (gloss : ecclesial angel)
    (transfer : ∀ p, ecclesial p → bridal p)
    (gift : ∀ p, bridal p → endowed p)
    : endowed angel := gift _ (transfer _ gloss)

/-- ST Suppl. 95.4, arg. 2 Luke 12 and the wedding. -/
theorem calling_union_with_the_angels_a_wedding_implies_a_strict_bridal_gift_only_on_a_strict_reading_of_the_image
    (angelicUnion wedding strictEndowment : Prop)
    (gloss : angelicUnion)
    (figure : angelicUnion → wedding)
    (strictSense : wedding → strictEndowment)
    : strictEndowment := strictSense (figure gloss)

/-- ST Suppl. 95.4, arg. 3 Strength of spiritual union. -/
theorem a_measure_of_union_alone_would_carry_the_bridal_gift_to_angels_if_it_were_the_sole_rule
    (Person : Type)
    (human angel : Person)
    (union : Person → Nat)
    (endowed : Person → Prop)
    (person : endowed human)
    (degree : union human ≤ union angel)
    (monotone : ∀ p q, union p ≤ union q → endowed p → endowed q)
    : endowed angel := monotone _ _ degree person

/-- ST Suppl. 95.4, arg. 4 Spiritual creatures and the highest spirit. -/
theorem the_angelic_comparison_in_one_respect_would_control_the_marital_image_only_if_this_respect_were_decisive
    (Person : Type)
    (human angel : Person)
    (spiritRank nuptialRank : Person → Nat)
    (likeness : spiritRank human < spiritRank angel)
    (criterion : ∀ p q, spiritRank p < spiritRank q → nuptialRank p < nuptialRank q)
    : nuptialRank human < nuptialRank angel := criterion _ _ likeness

/-- ST Suppl. 95.4, arg. 5 The head of the angels. -/
theorem headship_transfers_to_a_marital_relation_only_if_their_respects_of_similarity_are_nested
    (Person : Type)
    (angel : Person)
    (underHead fitsBride : Person → Prop)
    (rule : underHead angel)
    (nested : ∀ p, underHead p → fitsBride p)
    : fitsBride angel := nested _ rule

/-- ST Suppl. 95.4, s. c. 1 Origen on four voices in the Song. -/
theorem distinguishing_the_companions_of_the_groom_from_the_bride_can_exclude_their_strict_dowry
    (Person : Type)
    (angel : Person)
    (companion bride dowered : Person → Prop)
    (origen : companion angel)
    (different : ∀ p, companion p → ¬ bride p)
    (gift : ∀ p, dowered p → bride p)
    : ¬ dowered angel := fun h => different _ origen (gift _ h)

/-- ST Suppl. 95.4, s. c. 2 Exodus 4.25 as a figure. -/
theorem an_unchanged_angelic_union_lacks_the_new_relation_required_by_the_incarnational_reading_of_the_wedding
    (angelicBride newUnion : Prop)
    (event : ¬ newUnion)
    (meaning : angelicBride → newUnion)
    : ¬ angelicBride := fun h => event (meaning h)

/-- ST Suppl. 95.4, co. The goods themselves and the aptness of a name. -/
theorem a_missing_specific_likeness_limits_a_proper_metaphor_without_destroying_every_analogy
    (Person : Type)
    (angel : Person)
    (sharesGift sameSpecies broad strict : Person → Prop)
    (angelic : sharesGift angel ∧ ¬ sameSpecies angel)
    (broadGround : ∀ p, sharesGift p → broad p)
    (strictGround : ∀ p, strict p → sameSpecies p)
    : broad angel ∧ ¬ strict angel := ⟨broadGround _ angelic.1,fun h => angelic.2 (strictGround _ h)⟩

/-- ST Suppl. 95.4, ad 1 Different respects of membership. -/
theorem sharing_ecclesial_unity_does_not_supply_identity_of_species_with_the_incarnate_groom
    (Person : Type)
    (angel : Person)
    (ecclesial sameSpecies : Person → Prop)
    (member : ecclesial angel ∧ ¬ sameSpecies angel)
    : ¬ (∀ p, ecclesial p → sameSpecies p) := fun h => member.2 (h _ member.1)

/-- ST Suppl. 95.4, ad 2 The range of the metaphor. -/
theorem a_broad_sense_of_espousal_allows_the_parallel_broad_sense_of_endowment
    (union broadWedding broadGift : Prop)
    (angelic : union)
    (gloss : union → broadWedding)
    (transfer : broadWedding → broadGift)
    : broadGift := transfer (gloss angelic)

/-- ST Suppl. 95.4, ad 3 Union and the nature of the parties. -/
theorem spiritual_union_is_compatible_with_lacking_one_of_the_stricter_criteria_for_spousal_union
    (spiritual sameSpecies properBride : Prop)
    (relation : spiritual ∧ ¬ sameSpecies)
    (criterion : properBride → sameSpecies)
    : spiritual ∧ ¬ properBride := ⟨relation.1,fun h => relation.2 (criterion h)⟩

/-- ST Suppl. 95.4, ad 4 The limit of the resemblance. -/
theorem similarity_in_spiritual_operation_cannot_establish_identity_of_species_with_divine_nature
    (similar creatureDifference sameSpecies : Prop)
    (angel : similar ∧ creatureDifference)
    (boundary : sameSpecies → ¬ creatureDifference)
    : similar ∧ ¬ sameSpecies := ⟨angel.1,fun h => boundary h angel.2⟩

/-- ST Suppl. 95.4, ad 5 Part, head and bride. -/
theorem the_earlier_headship_argument_uses_common_fruition_and_membership_without_requiring_the_bridal_species_condition
    (Person Kind : Type)
    (angel : Person)
    (human angelic : Person → Prop)
    (endOf : Person → Kind)
    (fruition : Kind)
    (member headed sameSpecies : Person → Prop)
    (destiny : ∀ p, human p ∨ angelic p → endOf p = fruition)
    (order : ∀ p, endOf p = fruition → member p)
    (head : ∀ p, member p → headed p)
    (caseOfAngel : angelic angel ∧ ¬ sameSpecies angel)
    : headed angel ∧ ¬ sameSpecies angel := ⟨(Aquinas.HeadAndMembers.different_natures_can_share_one_end_and_head _ _ _ _ _ _ destiny order head).2 _ caseOfAngel.1,caseOfAngel.2⟩

end Aquinas.Supplement
