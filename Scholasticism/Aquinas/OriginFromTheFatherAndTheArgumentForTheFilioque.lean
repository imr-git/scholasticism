import Scholasticism.Aquinas.TheCommonWordsAndTheProperNameHolySpirit

namespace Aquinas.Prima

/-- ST I. 36.2, arg. 1 The wording of John 15. -/
theorem requiring_explicit_scriptural_words_for_every_confession_would_exclude_an_uncited_formula
    (Kind : Type)
    (fromFather fromSon : Kind)
    (expressed confessed : Kind → Prop)
    (john : expressed fromFather ∧ ¬ expressed fromSon)
    (rule : ∀ f, confessed f → expressed f)
    : expressed fromFather ∧ ¬ confessed fromSon := ⟨john.1,fun h => john.2 (rule _ h)⟩

/-- ST I. 36.2, arg. 2 The extent of the creedal prohibition. -/
theorem a_prohibition_of_every_new_creedal_phrase_would_apply_to_the_latin_addition
    (Kind : Type)
    (creed phrase : Kind)
    (alreadyIn added prohibited : Kind → Prop)
    (earlier : alreadyIn creed ∧ ¬ alreadyIn phrase)
    (addition : added phrase)
    (blanket : ∀ f, added f → prohibited f)
    : prohibited phrase ∧ phrase ≠ creed := ⟨blanket _ addition,fun e => earlier.2 (e.symm ▸ earlier.1)⟩

/-- ST I. 36.2, arg. 3 Spirit of the Son and from the Son. -/
theorem damascenes_two_spirit_titles_alone_admit_a_model_reserving_origin_to_the_father
    (Person : Type)
    (father son spirit : Person)
    (spiritOf : Person → Person → Prop)
    (paternal : spiritOf spirit father)
    (filial : spiritOf spirit son)
    (persons : father ≠ son)
    : ∃ source : Person → Prop, source father ∧ ¬ source son ∧ spiritOf spirit father ∧ spiritOf spirit son ∧ ¬ (∀ p, spiritOf spirit p → source p) := Lombard.the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father father son spirit spiritOf paternal filial persons

/-- ST I. 36.2, arg. 4 The tradition concerning Andrew. -/
theorem the_testimony_about_remaining_in_the_son_excludes_origin_from_him_only_if_remaining_and_origin_are_incompatible
    (Person : Type)
    (father son spirit : Person)
    (remains proceeds : Person → Person → Prop)
    (tradition : proceeds spirit father ∧ remains spirit son)
    (rule : ∀ p q, remains p q → ¬ proceeds p q)
    : proceeds spirit father ∧ ¬ proceeds spirit son := ⟨tradition.1,rule _ _ tradition.2⟩

/-- ST I. 36.2, arg. 5 Breath and spoken words. -/
theorem using_vocal_breath_as_the_governing_analogy_would_transfer_the_wrong_direction_of_dependence
    (Kind : Type)
    (human divine : Kind)
    (breathFromWord : Kind → Prop)
    (voice : ¬ breathFromWord human)
    (transfer : breathFromWord divine → breathFromWord human)
    : ¬ breathFromWord divine := fun h => voice (transfer h)

/-- ST I. 36.2, arg. 6 The meaning of perfectly from the Father. -/
theorem a_second_completing_source_is_superfluous_if_the_first_already_supplies_every_perfection
    (Kind : Type)
    (supplied addedToComplete : Kind → Prop)
    (fullness : ∀ p, supplied p)
    (supplement : ∀ p, addedToComplete p → ¬ supplied p)
    : ¬ (∃ p, addedToComplete p) := fun ⟨p,h⟩ => supplement _ h (fullness p)

/-- ST I. 36.2, arg. 7 A counterfactual from Anselm. -/
theorem distinct_modes_of_origin_would_distinguish_their_subjects_without_a_further_personal_source_under_anselms_premise
    (Person Kind : Type)
    (son spirit : Person)
    (birth procession : Kind)
    (mode : Person → Kind)
    (filial : mode son = birth)
    (spiritual : mode spirit = procession)
    (different : birth ≠ procession)
    : son ≠ spirit := fun e => different (filial.symm.trans ((congrArg mode e).trans spiritual))

/-- ST I. 36.2, s. c. The Latin creed cited as Athanasius. -/
theorem the_quicumque_confesses_procession_from_both_while_excluding_creation_and_filiation
    (Person : Type)
    (father son spirit : Person)
    (proceeds : Person → Person → Prop)
    (made created begotten : Person → Prop)
    (source : proceeds spirit father ∧ proceeds spirit son)
    (exclusions : ¬ made spirit ∧ ¬ created spirit ∧ ¬ begotten spirit)
    : (proceeds spirit father ∧ proceeds spirit son) ∧ (¬ made spirit ∧ ¬ created spirit) ∧ ¬ (∀ p, proceeds p father → begotten p) := ⟨source,⟨exclusions.1,exclusions.2.1⟩,fun all => exclusions.2.2 (all _ source.1)⟩

/-- ST I. 36.2, co. One Father stands in two relations. -/
theorem the_fathers_two_nonopposed_relations_are_a_counterexample_to_counting_persons_by_distinct_relations_alone
    (Kind Person : Type)
    (paternity spiration : Kind)
    (father : Person)
    (bearer : Kind → Person)
    (opposed : Kind → Kind → Prop)
    (two : paternity ≠ spiration)
    (relations : bearer paternity = father ∧ bearer spiration = father)
    (unopposed : ¬ opposed paternity spiration)
    : (bearer paternity = bearer spiration ∧ ¬ opposed paternity spiration) ∧ ¬ (∀ x y, bearer x = bearer y → x = y) := by
  have one := relations.1.trans relations.2.symm
  exact ⟨⟨one,unopposed⟩,fun all => two (all _ _ one)⟩

/-- ST I. 36.2, co. The disjunction of two possible directions. -/
theorem from_distinct_persons_and_opposition_of_origin_only_the_son_to_spirit_direction_remains
    (Person : Type)
    (son spirit : Person)
    (originates opposes : Person → Person → Prop)
    (persons : son ≠ spirit)
    (personal : ∀ p q, p ≠ q → opposes p q)
    (sourceRule : ∀ p q, opposes p q → originates p q ∨ originates q p)
    (noReverse : ¬ originates spirit son)
    : (opposes son spirit ∧ originates son spirit) ∧ ¬ originates spirit son := by
  have h := the_latin_argument_for_procession_from_the_son Person son spirit originates opposes persons personal sourceRule noReverse
  exact ⟨⟨personal _ _ persons,h⟩,noReverse⟩

/-- ST I. 36.2, co. The order of love and the mental word. -/
theorem the_love_of_an_object_requires_its_intellectual_presentation_under_the_psychological_argument
    (Kind Person : Type)
    (object : Kind)
    (son spirit : Person)
    (loves apprehends : Kind → Prop)
    (depends originates : Person → Person → Prop)
    (actual : loves object)
    (intentional : ∀ x, loves x → apprehends x)
    (trinitarian : ∀ x, loves x → apprehends x → depends spirit son)
    (bridge : ∀ p q, depends p q → originates q p)
    : apprehends object ∧ depends spirit son ∧ originates son spirit := by
  have known := intentional _ actual
  have h := trinitarian _ actual known
  exact ⟨known,h,bridge _ _ h⟩

/-- ST I. 36.2, co. The blacksmith and the knives. -/
theorem the_blacksmiths_many_knives_do_not_meet_the_immateriality_premise_of_the_argument_from_order
    (Kind : Type)
    (knives persons : Kind)
    (fromOne material ordered byOrigin : Kind → Prop)
    (works : fromOne knives ∧ material knives ∧ ¬ ordered knives)
    (subjects : fromOne persons ∧ ¬ material persons)
    (principle : ∀ p, fromOne p → ¬ ordered p → material p)
    (natural : ordered persons → byOrigin persons)
    : (ordered persons ∧ byOrigin persons) ∧ ¬ (∀ p, fromOne p → ordered p) := by
  have o : ordered persons := Classical.byContradiction (fun n => subjects.2 (principle _ subjects.1 n))
  exact ⟨⟨o,natural o⟩,fun all => works.2.2 (all _ works.1)⟩

/-- ST I. 36.2, co. What the Latin verb covers. -/
theorem the_broad_latin_rule_from_any_origin_to_procession_does_not_make_every_mode_of_origin_identical
    (Kind : Type)
    (ray stream : Kind)
    (origin procession : Kind → Prop)
    (mode : Kind → Kind)
    (instances : origin ray ∧ origin stream)
    (latin : ∀ x, origin x → procession x)
    (different : mode ray ≠ mode stream)
    : (procession ray ∧ procession stream) ∧ ¬ (∀ x y, procession x → procession y → mode x = mode y) := by
  have r := latin _ instances.1
  have s := latin _ instances.2
  exact ⟨⟨r,s⟩,fun all => different (all _ _ r s)⟩

/-- ST I. 36.2, ad 1 What the Spirit receives. -/
theorem the_sons_receiving_clause_supplies_a_separate_interpretive_premise_beyond_the_fathers_explicit_mention
    (Person : Type)
    (father son : Person)
    (source receptionFrom : Person → Prop)
    (johnFifteen : source father)
    (johnSixteen : receptionFrom son)
    (reading : ∀ x, receptionFrom x → source x)
    (distinction : son ≠ father)
    : (source father ∧ source son) ∧ ¬ (∀ p, source p → p = father) := by
  have s := reading _ johnSixteen
  have h := Lombard.affirming_one_source_does_not_encode_its_exclusivity father son source johnFifteen s distinction
  exact ⟨⟨h.1,s⟩,h.2⟩

/-- ST I. 36.2, ad 1 The scope of the exceptive expression. -/
theorem the_sons_self_knowledge_blocks_an_unqualified_exclusion_in_the_matthew_parallel
    (Kind : Type)
    (father son : Kind)
    (knowsSon : Kind → Prop)
    (selfKnowledge : knowsSon son)
    (persons : son ≠ father)
    : ¬ (∀ p, knowsSon p → p = father) := by
  intro exclusive
  have h := a_subject_exclusion_in_matthew_would_make_the_father_the_only_knower_even_for_a_common_act Kind father son knowsSon exclusive persons
  exact h.1 selfKnowledge

/-- ST I. 36.2, ad 2 How a council explains an earlier confession. -/
theorem chalcedons_explanation_of_the_earlier_creed_distinguishes_additional_words_from_a_different_faith
    (Kind : Type)
    (clarification : Kind)
    (added contrary censured : Kind → Prop)
    (newWords : added clarification)
    (agreement : ¬ contrary clarification)
    (meaning : ∀ f, censured f → contrary f)
    : (∃ f, added f ∧ ¬ censured f) ∧ ¬ (∀ f, added f → censured f) := by
  have h := Lombard.addition_alone_is_insufficient_on_the_contrary_teaching_rule clarification added contrary censured newWords agreement meaning
  exact ⟨h,fun all => h.elim (fun f hf => hf.2 (all _ hf.1))⟩

/-- ST I. 36.2, ad 3 The reported alternative reading of Damascene. -/
theorem refusing_a_formula_and_asserting_its_negation_are_two_different_attitudes
    (Kind : Type)
    (undecided : Kind)
    (affirms denies : Kind → Prop)
    (suspension : ¬ affirms undecided ∧ ¬ denies undecided)
    : ¬ (∀ x, ¬ affirms x → denies x) := fun all => suspension.2 (all _ suspension.1)

/-- ST I. 36.2, ad 3 Two original formulations. -/
theorem theodoret_and_john_can_affirm_the_title_spirit_of_the_son_on_different_accounts_of_through_the_son
    (Kind : Type)
    (hypostatic economic : Kind)
    (throughSon : Kind → Prop)
    (reading : ¬ throughSon hypostatic ∧ throughSon economic)
    : hypostatic ≠ economic ∧ ¬ (∀ s t, throughSon s → throughSon t) := ⟨fun e => reading.1 (e.symm ▸ reading.2),fun all => reading.1 (all economic hypostatic reading.2)⟩

/-- ST I. 36.2, ad 4 Remaining in the one from whom one proceeds. -/
theorem the_son_who_remains_in_the_father_defeats_the_general_exclusion_from_remaining_to_no_origin
    (Person : Type)
    (son father spirit : Person)
    (remains proceeds : Person → Person → Prop)
    (filial : remains son father ∧ proceeds son father)
    (baptism : remains spirit son)
    : remains spirit son ∧ ¬ (∀ x y, remains x y → ¬ proceeds x y) := ⟨baptism,fun all => all _ _ filial.1 filial.2⟩

/-- ST I. 36.2, ad 5 Two human analogues. -/
theorem the_order_of_breath_and_voice_does_not_explain_the_order_of_love_and_the_mental_word
    (Kind : Type)
    (voice mind : Kind)
    (fromWord : Kind → Prop)
    (sound : ¬ fromWord voice)
    (appetite : fromWord mind)
    : mind ≠ voice ∧ ¬ (∀ x, ¬ fromWord x) := ⟨fun e => sound (e ▸ appetite),fun all => all _ appetite⟩

/-- ST I. 36.2, ad 6 The exception set by filiation. -/
theorem sharing_one_spirative_power_does_not_distribute_the_sons_own_generation_to_himself
    (Kind : Type)
    (spiration begettingSon : Kind)
    (paternal filial opposed : Kind → Prop)
    (father : paternal spiration ∧ paternal begettingSon)
    (distinction : ¬ opposed spiration ∧ opposed begettingSon)
    (transfer : ∀ x, paternal x → ¬ opposed x → filial x)
    (selfBirth : ¬ filial begettingSon)
    : filial spiration ∧ ¬ (∀ x, paternal x → filial x) := ⟨transfer _ father.1 distinction.1,fun all => selfBirth (all _ father.2)⟩

/-- ST I. 36.2, ad 7 The difference of origin in Aquinas’s reply. -/
theorem the_latin_account_of_the_two_origins_distinguishes_them_by_the_presence_of_the_son_among_the_spirits_sources
    (Person : Type)
    (father son spirit : Person)
    (sourceOf : Person → Person → Prop)
    (born : sourceOf father son ∧ ¬ sourceOf son son)
    (breathed : sourceOf father spirit ∧ sourceOf son spirit)
    : (sourceOf father son ∧ sourceOf father spirit) ∧ ¬ (∀ p, sourceOf p son ↔ sourceOf p spirit) := ⟨⟨born.1,breathed.1⟩,fun all => born.2 ((all son).mpr breathed.2)⟩

end Aquinas.Prima
