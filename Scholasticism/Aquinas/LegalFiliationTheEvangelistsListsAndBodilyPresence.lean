import Scholasticism.Aquinas.TertiaConception
import Scholasticism.Aquinas.AdamTheDavidicPromiseAndTheTwoKindsOfDescent

namespace Aquinas.LegalFiliationTheEvangelistsListsAndBodilyPresence

/-- III.31.3, arg. 1. The objection uses Isaiah 53 to deny that the generation may be narrated. Identifying the subject described as ineffable with the succession Matthew lists is the step needed for its criticism. -/
theorem isaiahs_question_would_exclude_the_evangels_genealogies_only_if_the_ineffable_generation_were_the_one_enumerated
    {G : Type}
    (narratable : G → Prop)
    (isaiah matthew : G)
    (prophet : ¬ narratable isaiah)
    (same : isaiah = matthew) :
    ¬ narratable matthew := same ▸ prophet

/-- III.31.3, ad 1. Jerome construes Isaiah’s question of divine generation and Matthew’s account as naming ancestors according to the flesh. Aquinas also leaves the mode of the Incarnation ineffable. The three objects of inquiry can be assigned distinct explanatory scopes. -/
theorem enumerating_human_ancestors_does_not_amount_to_an_account_of_the_divine_generation_or_the_manner_of_the_union
    {G : Type}
    (canList : G → Prop)
    (eternal ancestors mode : G)
    (human : canList ancestors)
    (divine : ¬ canList eternal)
    (union : ¬ canList mode) :
    (ancestors ≠ eternal ∧ ancestors ≠ mode) ∧ canList ancestors := ⟨⟨fun eq => divine (eq ▸ human),fun eq => union (eq ▸ human)⟩,human⟩

/-- III.31.3, arg. 2. The objection sets Jacob begetting Joseph in Matthew against Joseph called son of Heli in Luke. The contradiction follows only if both statements ascribe natural fatherhood to distinct persons and that relation is unique. -/
theorem distinct_names_yield_a_contradiction_only_when_both_are_assigned_to_a_unique_relation_of_natural_fatherhood
    {P : Type}
    (naturalFather : P → Prop)
    (jacob heli : P)
    (uniqueness : ∀ a b, naturalFather a → naturalFather b → a = b)
    (matthew : naturalFather jacob)
    (distinction : jacob ≠ heli) :
    ¬ naturalFather heli := fun luke => distinction (uniqueness _ _ matthew luke)

/-- III.31.3, ad 2. Aquinas reports several harmonizations and gives the family account preserved by Julius Africanus. Jacob begets Joseph, and Heli is the childless brother to whom Joseph is reckoned under the levirate rule. The argument establishes compatibility under those reported premises. -/
theorem africanuss_distinction_of_fathers_by_nature_and_by_law_gives_a_consistent_reading_of_jacob_and_heli
    {P : Type}
    (begot inheritsFor countedFather : P → P → Prop)
    (jacob heli joseph : P)
    (matthew : begot jacob joseph)
    (law : inheritsFor joseph heli)
    (reckoning : ∀ c p, inheritsFor c p → countedFather p c)
    (distinct : jacob ≠ heli)
    (unique : ∀ a b c, begot a c → begot b c → a = b) :
    (begot jacob joseph ∧ countedFather heli joseph) ∧ ¬ begot heli joseph := ⟨⟨matthew,reckoning _ _ law⟩,fun p => distinct (unique _ _ _ matthew p)⟩

/-- III.31.3, arg. 3. Matthew’s genealogy is counted as forty-two generations and Luke’s as seventy-seven with the two endpoints included. If two accounts must contain equal numbers to pursue precisely the same convention, the counts defeat that identity. The accounts’ trustworthiness is a separate issue. -/
theorem different_lengths_and_directions_of_the_lists_require_an_assumption_of_identical_scope_before_they_can_count_as_conflict
    {N : Type}
    (count : N → Nat)
    (sameConvention : N → N → Prop)
    (matthew luke : N)
    (counts : count matthew = 42 ∧ count luke = 77)
    (convention : ∀ a b, sameConvention a b → count a = count b) :
    ¬ sameConvention matthew luke := by
  intro same
  have claimed := convention _ _ same
  omega

/-- III.31.3, ad 3. Aquinas reads Matthew’s descent as assumption of human mortality and Luke’s ascent from baptism as cleansing and reconciliation. The earlier direction lemma can be applied to the common segment between Christ and a shared ancestor. It need not identify the complete lists or their lengths. -/
theorem descending_from_ancestors_and_ascending_from_christ_can_express_different_theological_ends
    {E F : Type}
    (matthew luke : E)
    (first last : E → F)
    (christ ancestor : F)
    (signifiesAssumption signifiesReconciliation : E → Prop)
    (descent : first matthew = ancestor ∧ last matthew = christ)
    (ascent : first luke = christ ∧ last luke = ancestor)
    (different : ancestor ≠ christ)
    (intentions : signifiesAssumption matthew ∧ signifiesReconciliation luke) :
    (last matthew = first luke ∧ first matthew ≠ first luke) ∧ signifiesAssumption matthew ∧ signifiesReconciliation luke := ⟨Aquinas.Tertia.two_ordered_genealogies_need_not_use_the_same_direction E F matthew luke first last christ ancestor descent ascent different,intentions⟩

/-- III.31.3, arg. 4. The objection compares the succession given in Kings with Matthew’s compression. Four consecutive parent-to-child steps with the generation increasing by one make the first and last four generations apart rather than one. -/
theorem the_three_omitted_kings_block_a_reading_of_joram_and_ozias_as_immediate_father_and_son
    {P : Type}
    (generation : P → Nat)
    (joram ochozias joas amasias ozias : P)
    (one : generation ochozias = generation joram + 1)
    (two : generation joas = generation ochozias + 1)
    (three : generation amasias = generation joas + 1)
    (four : generation ozias = generation amasias + 1) :
    generation ozias = generation joram + 4 ∧ generation ozias ≠ generation joram + 1 := by omega

/-- III.31.3, ad 4. Jerome’s explanation of the names omitted concerns selection in the sacred line. Even before evaluating his stated reason for the omissions, Joram’s descent to Ozias remains genealogically possible by composing the four links in Kings. -/
theorem an_abridgment_of_a_genealogy_can_preserve_descent_across_three_omitted_generations
    {P : Type}
    (ancestor : P → P → Prop)
    (joram ochozias joas amasias ozias : P)
    (one : ancestor joram ochozias)
    (two : ancestor ochozias joas)
    (three : ancestor joas amasias)
    (four : ancestor amasias ozias)
    (trans : ∀ a b c, ancestor a b → ancestor b c → ancestor a c) :
    ancestor joram ozias := trans _ _ _ (trans _ _ _ (trans _ _ _ one two) three) four

/-- III.31.3, arg. 5. The objection enumerates Tamar, Ruth and the wife of Uriah. The reply also names Rahab, as does Matthew 1:5. In the four-name comparison the first inventory is nonexhaustive. This textual observation preserves the question about selective mention of relatives. -/
theorem the_three_women_listed_in_the_objection_cannot_form_an_exhaustive_list_if_rahab_is_also_named
    {P : Type}
    (listed : P → Prop)
    (tamar ruth wifeOfUriah rahab : P)
    (witness : listed rahab)
    (distinction : rahab ≠ tamar ∧ rahab ≠ ruth ∧ rahab ≠ wifeOfUriah) :
    ¬ (∀ p, listed p → p = tamar ∨ p = ruth ∨ p = wifeOfUriah) := by
  intro exhaustive
  rcases exhaustive _ witness with h | h | h
  · exact distinction.1 h
  · exact distinction.2.1 h
  · exact distinction.2.2 h

/-- III.31.3, ad 5. Aquinas reads the selected mothers with Jerome and further lists reasons for naming particular brothers. Ruth’s stated description as a foreigner and the naming of the wife of Uriah after her husband show why the inclusion of a name need not carry one uniform identifying feature. -/
theorem ruths_status_as_a_foreigner_is_a_different_ground_of_mention_from_the_fault_ascribed_to_another_ancestor
    {P : Type}
    (named foreign identifiedByHusband : P → Prop)
    (ruth bathsheba : P)
    (first : named ruth ∧ foreign ruth)
    (second : named bathsheba ∧ identifiedByHusband bathsheba)
    (difference : ¬ identifiedByHusband ruth) :
    (named ruth ∧ named bathsheba) ∧ ¬ (∀ p, named p → identifiedByHusband p) := ⟨⟨first.1,second.1⟩,fun all => difference (all _ first.1)⟩

/-- III.31.4, arg. 1. This objection starts from a historical ranking of male over female and generalizes it into a choice of the source of Christ’s flesh. Its conclusion depends on the additional rule that every circumstance of origin must reproduce the proposed ranking. -/
theorem an_objector_who_ranks_two_sources_of_flesh_requires_that_ranking_to_govern_what_the_word_should_assume
    {S : Type}
    (ranks preferred : S → S → Prop)
    (male female : S)
    (ranking : ranks male female)
    (transfer : ∀ a b, ranks a b → preferred a b) :
    preferred male female := transfer _ _ ranking

/-- III.31.4, ad 1. Aquinas quotes Augustine’s appeal to address men through the sex of the Incarnate and women through the sex of the mother. A represented sex and a maternal sex can both be included in the scope of his exhortation on distinct grounds. -/
theorem according_to_augustines_exhortation_the_sex_assumed_and_the_sex_of_the_mother_can_each_ground_a_distinct_acknowledgment
    {S : Type}
    (represented maternal acknowledged : S → Prop)
    (male female : S)
    (assumption : represented male)
    (nativity : maternal female)
    (recognition : ∀ s, represented s ∨ maternal s → acknowledged s) :
    acknowledged male ∧ acknowledged female := ⟨recognition _ (Or.inl assumption),recognition _ (Or.inr nativity)⟩

/-- III.31.4, arg. 2. The objection appeals to God filling heaven and earth and to a child being in the womb. It must treat bodily location as an absolute bound on personal presence before it can exclude the conception. -/
theorem jeremiahs_heaven_and_earth_exclude_local_embodiment_only_if_the_location_of_the_body_bounds_divine_presence
    {P : Type}
    (divinePresent bodilyPresent : P → Prop)
    (elsewhere : P)
    (universal : divinePresent elsewhere)
    (limitedBody : ¬ bodilyPresent elsewhere)
    (conflation : ∀ p, divinePresent p → bodilyPresent p) :
    False := limitedBody (conflation _ universal)

/-- III.31.4, ad 2. Augustine answers Faustus that the Son’s bodily presence in the womb implies neither abandonment of the Father nor withdrawal from governing the world. Lombard’s treatment of the same distinction in John Damascene supplies a paired lemma about one subject present according to different respects. -/
theorem remaining_divinely_present_outside_the_womb_is_compatible_with_personal_embodiment_in_it
    {P L : Type}
    (word : P)
    (womb elsewhere : L)
    (body divine : P → L → Prop)
    (birth : body word womb)
    (located : ¬ body word elsewhere)
    (godhead : ∀ l, divine word l) :
    body word womb ∧ divine word womb ∧ (∃ l, divine word l ∧ ¬ body word l) := by
  have prior := Lombard.bodily_circumscription_and_divine_presence_can_belong_to_the_same_word word womb elsewhere body divine birth located godhead
  exact ⟨birth,prior.1,prior.2.1⟩

/-- III.31.4, arg. 3. The objector reads Job’s rhetorical question as universally attaching impurity to birth from a woman and invokes the purity of Wisdom. Both descriptions can conflict only under that universal interpretation. -/
theorem jobs_question_would_exclude_the_birth_only_if_everyone_born_of_a_woman_were_impure_in_the_same_respect
    {P : Type}
    (bornFromWoman impure : P → Prop)
    (christ : P)
    (wisdom : ¬ impure christ)
    (reading : ∀ p, bornFromWoman p → impure p) :
    ¬ bornFromWoman christ := fun born => wisdom (reading _ born)

/-- III.31.4, ad 3. Aquinas distinguishes the relevant matter and the immutable divine nature. In the image he attributes to Augustine, a ray can act upon what it reaches without taking on its uncleanness. The theological argument applies the distinction of acting and receiving to divine immutability. -/
theorem the_assumed_human_birth_does_not_make_the_immutable_divinity_a_subject_of_pollution
    {S : Type}
    (actsOn mutable contractsDefect : S → Prop)
    (word : S)
    (agency : actsOn word)
    (divine : ¬ mutable word)
    (subject : ∀ s, contractsDefect s → mutable s) :
    (actsOn word ∧ ¬ contractsDefect word) ∧ ¬ (∀ s, actsOn s → contractsDefect s) := by
  have pure : ¬ contractsDefect word := fun change => divine (subject _ change)
  exact ⟨⟨agency,pure⟩,fun all => pure (all _ agency)⟩

/-- III.31.4, s. c.. Here Galatians 4:4 is invoked for the female source of the nativity. The lexical explanation at III.28.1 ad 3 already separated that description from the question of prior relations. -/
theorem pauls_made_of_a_woman_identifies_the_female_source_of_the_human_nativity
    {P : Type}
    (madeOfWoman fromWoman : P → Prop)
    (christ : P)
    (paul : madeOfWoman christ)
    (reading : ∀ p, madeOfWoman p → fromWoman p) :
    fromWoman christ := reading _ paul

end Aquinas.LegalFiliationTheEvangelistsListsAndBodilyPresence
