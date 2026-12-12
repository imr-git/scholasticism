import Scholasticism.Lombard.EternalGiftArguments
namespace Lombard

/-- I.19.7 and 9. The two divine persons violate the proposed one-countable-nature-per-individual rule. -/
theorem divine_nature_does_not_count_persons_as_individual_natures {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (persons : father ≠ son)
    (one : nature father = nature son) :
    ¬ (∀ a b, nature a = nature b → a = b) := by
  intro asIndividuals
  exact persons (asIndividuals father son one)

/-- I.19.8–9. The material model entails strict increase when a second such part is joined. -/
theorem the_gold_statue_model_requires_an_increase_absent_from_divine_greatness
    (one pair : Nat)
    (materialPartition : Prop)
    (whole : pair = one)
    (statues : materialPartition → one + 1 ≤ pair) :
    ¬ materialPartition := by
  intro gold
  have increase := statues gold
  omega

/-- I.19.11–12. Augustine’s identity of greatness and truth defeats the additive reading. -/
theorem an_increase_in_divine_greatness_would_require_more_truth_of_being
    (greaterInGreatness greaterInTruth tripleComposition : Prop)
    (identity : greaterInGreatness → greaterInTruth)
    (truth : ¬ greaterInTruth)
    (triple : tripleComposition → greaterInGreatness) :
    ¬ greaterInGreatness ∧ ¬ tripleComposition := by
  have equal : ¬ greaterInGreatness := fun h => truth (identity h)
  exact ⟨equal, fun h => equal (triple h)⟩

/-- I.20.3, Opinionem haeretici. The accepted asymmetry of lineage is compatible with equal power. -/
theorem asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin {Person Power : Type}
    (father son : Person)
    (receivesFrom : Person → Person → Prop)
    (degree : Person → Power)
    (origin : receivesFrom son father)
    (underived : ¬ receivesFrom father son)
    (measure : degree son = degree father) :
    (∃ a b, receivesFrom a b ∧ ¬ receivesFrom b a) ∧ ¬ (∀ a b, receivesFrom a b → degree a ≠ degree b) := by
  exact ⟨⟨son, father, origin, underived⟩, fun h => h son father origin measure⟩

/-- I.21.3. Presence with God and being God are different predicates. -/
theorem the_trinity_can_be_the_only_god_while_accompanied_by_a_saint {Being : Type}
    (trinity saint : Being)
    (divine : Being → Prop)
    (withBeing : Being → Being → Prop)
    (onlyGod : ∀ x, divine x → x = trinity)
    (companion : withBeing saint trinity)
    (distinct : saint ≠ trinity) :
    ∃ x, withBeing x trinity ∧ ¬ divine x := by
  exact ⟨saint, companion, fun h => distinct (onlyGod saint h)⟩

/-- I.19 c.10, SCTA pll1d19c10-d1e3477, pll1d19c10-d1e3483, pll1d19c10-d1e3492. Lombard distinguishes numbering different persons from positing separate instances of a nature. -/
theorem enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (distinguished : father ≠ son)
    (oneReality : nature father = nature son) :
    ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  intro transfers
  exact transfers father son distinguished oneReality

/-- I.19 c.4 (printed paragraph headed 2,), SCTA pll1d19c4-d1e3503. Hilary tests a transfer by division against fullness in giver and recipient alike. -/
theorem partition_would_leave_both_the_giver_and_the_receiver_without_fullness {Perfection : Type}
    (communicated retained donorAfter recipientHas : Perfection → Prop)
    (gift remainder : Perfection)
    (given : communicated gift)
    (kept : retained remainder)
    (division : ∀ p, communicated p → ¬ donorAfter p)
    (partOnly : ∀ p, retained p → ¬ recipientHas p) :
    ¬ (∀ p, donorAfter p) ∧ ¬ (∀ p, recipientHas p) := by
  exact ⟨fun full => division gift given (full gift), fun full => partOnly remainder kept (full remainder)⟩

/-- I.21 c.3. Augustine reads the Spirit as the peace of the Father and the Son in John 17:3. SCTA pll1d21c3-d1e3569. -/
theorem an_unmentioned_person_can_be_understood_in_the_unity_named_by_john {Person : Type}
    (father son spirit : Person)
    (named understood : Person → Prop)
    (bondOf : Person → Person → Person → Prop)
    (first : named father)
    (second : named son)
    (silence : ¬ named spirit)
    (peace : bondOf spirit father son)
    (reading : ∀ p x y, named x → named y → bondOf p x y → understood p) :
    understood spirit ∧ ¬ (∀ p, understood p → named p) := by
  have included := reading spirit father son first second peace
  exact ⟨included, fun rule => silence (rule spirit included)⟩

/-- I.19. Augustine compares one, two and three through a single truth of being, from which greatness is inseparable. SCTA pll1d19c11-d1e3515. -/
theorem the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each {Person Truth Magnitude : Type}
    (single : Person)
    (divineTruth groupTruth : Truth)
    (among : Person → Prop)
    (truthOf : Person → Truth)
    (greatness : Truth → Magnitude)
    (present : ∃ p, among p)
    (one : ∀ p, truthOf p = divineTruth)
    (common : ∀ p, among p → truthOf p = groupTruth) :
    groupTruth = truthOf single ∧ greatness groupTruth = greatness (truthOf single) ∧ (∀ t, (∀ p, among p → truthOf p = t) → t = groupTruth) := by
  obtain ⟨p, hp⟩ := present
  have groupGround := (common p hp).symm.trans (one p)
  have same := groupGround.trans (one single).symm
  exact ⟨same, congrArg greatness same, fun t describes => (describes p hp).symm.trans (common p hp)⟩

/-- I.21. Augustine combines the earlier comparison of greatness with personal restriction of the exclusive and inseparable company. SCTA pll1d21c1-d1e3502. -/
theorem equal_greatness_of_the_father_alone_and_the_three_together_is_compatible_with_perpetual_company {Person Truth Magnitude Time : Type}
    (father son : Person)
    (divineTruth groupTruth : Truth)
    (among paternal : Person → Prop)
    (truthOf : Person → Truth)
    (greatness : Truth → Magnitude)
    (togetherAt : Person → Person → Time → Prop)
    (included : among father)
    (one : ∀ p, truthOf p = divineTruth)
    (common : ∀ p, among p → truthOf p = groupTruth)
    (fatherhood : paternal father)
    (uniqueFather : ∀ p, paternal p → p = father)
    (distinct : son ≠ father)
    (inseparable : ∀ t, togetherAt father son t) :
    greatness (truthOf father) = greatness groupTruth ∧ (∀ p, paternal p ↔ p = father) ∧ ¬ (∃ t, ∀ p, togetherAt father p t → p = father) := by
  have magnitude := the_shared_truth_of_persons_considered_together_gives_the_greatness_of_each father divineTruth groupTruth among truthOf greatness ⟨father, included⟩ one common
  refine ⟨magnitude.2.1.symm, fun p => ⟨uniqueFather p, fun e => e ▸ fatherhood⟩, ?_⟩
  rintro ⟨t, alone⟩
  exact distinct (alone son (inseparable t))

/-- I.21. Augustine applies divine inseparability to the name in Revelation and to knowledge of the Father in the Gospel. SCTA pll1d21c3-d1e3523. -/
theorem the_exclusives_about_the_sons_name_and_knowledge_of_the_father_preserve_common_divine_knowledge {Person Nature Object : Type}
    (father son spirit : Person)
    (name fatherAsKnown : Object)
    (nature : Person → Nature)
    (knows : Nature → Object → Prop)
    (first : nature father = nature son)
    (third : nature spirit = nature son)
    (persons : father ≠ son)
    (apocalypse : knows (nature son) name)
    (gospel : knows (nature son) fatherAsKnown) :
    (knows (nature father) name ∧ knows (nature spirit) name) ∧ (knows (nature father) fatherAsKnown ∧ knows (nature spirit) fatherAsKnown) ∧ ¬ (∀ p, knows (nature p) name → p = son) := by
  have fatherKnows : knows (nature father) name := first ▸ apocalypse
  have spiritKnows : knows (nature spirit) name := third ▸ apocalypse
  exact ⟨⟨fatherKnows, spiritKnows⟩, ⟨first ▸ gospel, third ▸ gospel⟩, fun alone => persons (alone father fatherKnows)⟩

/-- I.19. Augustine, Confessions VII.4.6. Lombard cites identity to establish the simplicity of divine power. The surrounding text in Augustine applies it to the supposed case of forced corruption. SCTA pll1d19c2-d1e3500. -/
theorem identity_of_divine_will_and_power_excludes_the_deficit_required_for_compulsion {Reality Event : Type}
    (will power god : Reality)
    (outranks : Reality → Reality → Prop)
    (forcedAgainstWill : Event → Prop)
    (volition : will = god)
    (ability : power = god)
    (strict : ∀ x, ¬ outranks x x)
    (deficit : ∀ x, forcedAgainstWill x → outranks will power) :
    will = power ∧ ¬ outranks will power ∧ (∀ x, ¬ forcedAgainstWill x) := by
  have same := volition.trans ability.symm
  have balanced : ¬ outranks will power := fun h => strict power (same ▸ h)
  exact ⟨same, balanced, fun x compulsion => balanced (deficit x compulsion)⟩

/-- I.19. The Latin Psalm 101:25, as explained in Augustine, Exposition 101, sermon 2, section 10. The saints are the community in which divine years are present. SCTA pll1d19c2-d1e3521. -/
theorem the_psalmists_divine_years_are_present_with_the_saints_without_passing_like_temporal_years {Reality Community : Type}
    (years eternity essence temporalYear : Reality)
    (saints : Community)
    (passes : Reality → Prop)
    (presentIn : Reality → Community → Prop)
    (psalm : presentIn years saints)
    (yearsEternal : years = eternity)
    (simplicity : eternity = essence)
    (immutable : ¬ passes essence)
    (succession : passes temporalYear) :
    years = essence ∧ presentIn essence saints ∧ ¬ passes years ∧ temporalYear ≠ years := by
  have same := yearsEternal.trans simplicity
  have lasting : ¬ passes years := fun change => immutable (same ▸ change)
  exact ⟨same, same ▸ psalm, lasting, fun eq => lasting (eq ▸ succession)⟩

/-- I.19. The objector reads the same pattern of common predication in Peter and Paul and the divine persons. What this pattern by itself settles falls short of the contested numerical conclusion. SCTA pll1d19c9-d1e3499. -/
theorem predicating_one_kind_of_several_subjects_does_not_decide_whether_the_essence_of_those_subjects_is_numerically_one {Person Nature : Type}
    (father son peter paul : Person)
    (nature : Person → Nature)
    (human divine : Person → Prop)
    (persons : father ≠ son)
    (one : nature father = nature son)
    (deity : divine father ∧ divine son)
    (men : human peter ∧ human paul)
    (individuals : peter ≠ paul) :
    (∃ x y, x ≠ y ∧ human x ∧ human y) ∧ (∃ x y, x ≠ y ∧ divine x ∧ divine y ∧ nature x = nature y) ∧ ¬ (∀ x y, nature x = nature y → x = y) := by
  have different := divine_nature_does_not_count_persons_as_individual_natures father son nature persons one
  exact ⟨⟨peter,paul,individuals,men⟩,⟨father,son,persons,deity.1,deity.2,one⟩,different⟩

/-- I.19. Damascene denies that calling an individual particular means it possesses part of the nature. In his Christological setting he distinguishes the divine nature whole in every person from the incarnation of one hypostasis. SCTA pll1d19c9-d1e3503. -/
theorem particularity_of_the_hypostasis_can_coexist_with_the_whole_nature_and_an_act_proper_to_that_one_person {Person Perfection : Type}
    (father word : Person)
    (properShare assumesHumanity : Person → Prop)
    (intrinsic : Perfection → Prop)
    (possesses : Person → Perfection → Prop)
    (whole : ∀ p a, intrinsic a → possesses p a)
    (missingPerfection : ∀ p, properShare p → ∃ a, intrinsic a ∧ ¬ possesses p a)
    (distinct : father ≠ word)
    (incarnation : assumesHumanity word)
    (proper : ∀ p, assumesHumanity p → p = word) :
    (¬ properShare father ∧ ¬ properShare word) ∧ (assumesHumanity word ∧ ¬ assumesHumanity father) ∧ ¬ (∀ p q, (∀ a, intrinsic a → possesses p a ∧ possesses q a) → assumesHumanity p → assumesHumanity q) := by
  have complete := no_person_possesses_only_a_part properShare intrinsic possesses whole missingPerfection
  have notFather : ¬ assumesHumanity father := fun h => distinct (proper father h)
  refine ⟨⟨complete father,complete word⟩,⟨incarnation,notFather⟩,?_⟩
  intro transfer
  exact notFather (transfer word father (fun a h => ⟨whole word a h,whole father a h⟩) incarnation)

/-- I.19. The Master proposes an analogy of predication: God of each and all together, each personal name properly of its own subject. He presents this as a possible reading of Damascene that preserves Augustine’s caution about a genus or species. SCTA pll1d19c9-d1e3551. -/
theorem god_applies_to_the_three_together_and_to_each_while_father_cannot_be_predicated_under_both_scopes {Person Scope : Type}
    (father son : Person)
    (each : Person → Scope)
    (together : Scope)
    (included : Scope → Person → Prop)
    (divine : Person → Prop)
    (saysGod saysFather : Scope → Prop)
    (single : ∀ p q, included (each p) q ↔ q = p)
    (members : included together father ∧ included together son)
    (distinct : father ≠ son)
    (allDivine : ∀ p, included together p → divine p)
    (godRule : ∀ s, saysGod s ↔ ∀ p, included s p → divine p)
    (fatherRule : ∀ s, saysFather s ↔ ∀ p, included s p → p = father) :
    (saysGod together ∧ saysGod (each father) ∧ saysGod (each son)) ∧ (saysFather (each father) ∧ ¬ saysFather (each son) ∧ ¬ saysFather together) := by
  have singleton : ∀ p, divine p → saysGod (each p) := by
    intro p hp
    apply (godRule (each p)).2
    intro q includedQ
    exact ((single p q).1 includedQ) ▸ hp
  have fatherOnly := (fatherRule (each father)).2 (fun q h => (single father q).1 h)
  have noSon : ¬ saysFather (each son) := fun h => distinct ((fatherRule (each son)).1 h son ((single son son).2 rfl)).symm
  have noTogether : ¬ saysFather together := fun h => distinct ((fatherRule together).1 h son members.2).symm
  exact ⟨⟨(godRule together).2 allDivine,singleton father (allDivine father members.1),singleton son (allDivine son members.2)⟩,⟨fatherOnly,noSon,noTogether⟩⟩

/-- I.19. Fulgentius I.4 expressly cycles all three persons. The excerpt passes over the positive clause with the Son as subject but retains the general statement about none being outside another. The shared complete essence supports all six directions without identifying persons. SCTA pll1d19c4-d1e3480. -/
theorem the_ground_of_indwelling_in_the_whole_common_nature_covers_the_sons_two_directions_as_well_as_those_of_father_and_spirit {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (entireIn : Nature → Person → Prop)
    (indwells : Person → Person → Prop)
    (persons : father ≠ son)
    (sonNature : nature father = nature son)
    (spiritNature : nature father = nature spirit)
    (whole : ∀ p, entireIn (nature p) p)
    (meaning : ∀ x y, entireIn (nature x) y → indwells x y) :
    (indwells father son ∧ indwells father spirit) ∧ (indwells son father ∧ indwells son spirit) ∧ (indwells spirit father ∧ indwells spirit son) ∧ ¬ (∀ x y, nature x = nature y → x = y) := by
  have present : ∀ x y, nature x = nature y → indwells x y := fun x y same => meaning x y (same.symm ▸ whole y)
  have separate := divine_nature_does_not_count_persons_as_individual_natures father son nature persons sonNature
  have two := sonNature.symm.trans spiritNature
  exact ⟨⟨present father son sonNature,present father spirit spiritNature⟩,⟨present son father sonNature.symm,present son spirit two⟩,⟨present spirit father spiritNature.symm,present spirit son two.symm⟩,separate⟩

/-- I.19. Hilary III.1 formulates the difficulty through mutually surrounding containers. His own intervening sentence spells out the spatial objection. The reciprocal assertion and personal distinction are incompatible with a containment relation that allows mutual containment only of one and the same object. SCTA pll1d19c4-d1e3503. -/
theorem hilarys_reciprocal_indwelling_cannot_mean_that_each_of_two_distinct_persons_is_spatially_enclosed_by_the_other {Person : Type}
    (father son : Person)
    (indwells enclosedBy : Person → Person → Prop)
    (persons : father ≠ son)
    (both : indwells father son ∧ indwells son father)
    (containers : ∀ x y, enclosedBy x y → enclosedBy y x → x = y) :
    ¬ (enclosedBy father son ∧ enclosedBy son father) ∧ ¬ (∀ x y, indwells x y → enclosedBy x y) ∧ ¬ (∀ x y, indwells x y → x = y) := by
  have noEnclosure : ¬ (enclosedBy father son ∧ enclosedBy son father) := fun h => persons (containers father son h.1 h.2)
  exact ⟨noEnclosure,fun spatial => noEnclosure ⟨spatial father son both.1,spatial son father both.2⟩,fun collapse => persons (collapse father son both.1)⟩

/-- I.19. Ambrosiaster tests the Pauline words about God in Christ by asking whether the Son is present to the Father merely as an envoy such as a prophet. A common embassy admits different relations to the nature of the one who sends. SCTA pll1d19c4-d1e3641. -/
theorem a_prophets_representation_and_the_natural_sons_revelation_of_the_father_are_different_ways_of_god_working_through_one_sent {Person Nature : Type}
    (father son prophet : Person)
    (nature : Person → Nature)
    (sentBy worksThrough : Person → Person → Prop)
    (revealsNatureOf : Person → Person → Prop)
    (sonsMission : sentBy son father)
    (propheticMission : sentBy prophet father)
    (voice : ∀ x, sentBy x father → worksThrough father x)
    (sonship : nature son = nature father)
    (servant : nature prophet ≠ nature father)
    (image : ∀ x, sentBy x father → nature x = nature father → revealsNatureOf x father) :
    (worksThrough father son ∧ worksThrough father prophet) ∧ (revealsNatureOf son father ∧ nature prophet ≠ nature father) ∧ son ≠ prophet ∧ ¬ (∀ x, worksThrough father x → nature x = nature father) := by
  have apostolicVoice := voice prophet propheticMission
  have distinct : son ≠ prophet := fun same => servant ((congrArg nature same).symm.trans sonship)
  exact ⟨⟨voice son sonsMission,apostolicVoice⟩,⟨image son sonsMission sonship,servant⟩,distinct,fun general => servant (general prophet apostolicVoice)⟩

/-- I.19. Hilary VII.37–39 uses the image to explain how the Father is seen and the added personal name to exclude one solitary person. The scholastic excerpt places the phrase about united likeness within the account of divine birth. Both considerations can hold in the same case. SCTA pll1d19c4-d1e3616. -/
theorem seeing_the_father_in_the_son_as_his_image_preserves_the_distinction_of_the_persons_in_the_words_to_philip {Person Nature Observer : Type}
    (father son : Person)
    (philip : Observer)
    (nature : Person → Nature)
    (sees knowsThroughImage : Observer → Person → Prop)
    (imageOf begottenOf : Person → Person → Prop)
    (sight : sees philip son)
    (likeness : imageOf son father)
    (birth : begottenOf son father)
    (irreflexive : ∀ p, ¬ begottenOf p p)
    (common : nature son = nature father)
    (vision : ∀ v x y, sees v x → imageOf x y → nature x = nature y → knowsThroughImage v y) :
    (sees philip son ∧ knowsThroughImage philip father) ∧ son ≠ father ∧ (∃ p q, nature p = nature q ∧ p ≠ q) ∧ ¬ (∀ v p q, sees v p → knowsThroughImage v q → p = q) := by
  have shown := vision philip son father sight likeness common
  have persons : son ≠ father := fun same => irreflexive father (same ▸ birth)
  exact ⟨⟨sight,shown⟩,persons,⟨son,father,common,persons⟩,fun identity => persons (identity philip son father sight shown)⟩

/-- I.21. Lombard extends Augustine’s first reciprocal illustration to the explicit inseparability of the Spirit from the other two. SCTA pll1d21c1-d1e3480. -/
theorem the_company_named_in_the_objection_excludes_the_solitude_of_each_person_at_every_time {Person Time : Type}
    (father son spirit : Person)
    (together : Person → Person → Time → Prop)
    (solitary : Person → Time → Prop)
    (distinct : father ≠ son)
    (third : spirit ≠ father)
    (firstTwo : ∀ t, together father son t ∧ together son father t)
    (both : ∀ t, together spirit father t ∧ together spirit son t)
    (solitude : ∀ p t q, solitary p t → together p q t → p = q) :
    (∀ t, ¬ solitary father t ∧ ¬ solitary son t ∧ ¬ solitary spirit t) ∧ (∀ t, together spirit father t ∧ together spirit son t) := by
  constructor
  · intro t
    exact ⟨fun alone => distinct (solitude father t son alone (firstTwo t).1),
      fun alone => distinct (solitude son t father alone (firstTwo t).2).symm,
      fun alone => third (solitude spirit t father alone (both t).1)⟩
  · exact both

/-- I.21. The Master expressly extends an exclusion from paternity to the filial property and the property of procession. Scope of each title and absence of solitude enter as separate claims. SCTA pll1d21c1-d1e3502. -/
theorem each_of_the_three_personal_titles_can_be_proper_to_one_bearer_without_the_bearers_ever_being_solitary {Person Time Title : Type}
    (father son spirit : Person)
    (paternity filiation procession : Title)
    (bearer : Title → Person)
    (hasTitle : Person → Title → Prop)
    (together : Person → Person → Time → Prop)
    (solitary : Person → Time → Prop)
    (distinct : father ≠ son)
    (third : spirit ≠ father)
    (other : son ≠ spirit)
    (firstTwo : ∀ t, together father son t ∧ together son father t)
    (both : ∀ t, together spirit father t ∧ together spirit son t)
    (solitude : ∀ p t q, solitary p t → together p q t → p = q)
    (proper : ∀ p n, hasTitle p n ↔ p = bearer n)
    (names : bearer paternity = father ∧ bearer filiation = son ∧ bearer procession = spirit) :
    (∀ t, ¬ solitary father t ∧ ¬ solitary son t ∧ ¬ solitary spirit t) ∧ (hasTitle father paternity ∧ hasTitle son filiation ∧ hasTitle spirit procession) ∧ (¬ hasTitle son paternity ∧ ¬ hasTitle spirit paternity) ∧ (¬ hasTitle father filiation ∧ ¬ hasTitle spirit filiation) ∧ (¬ hasTitle father procession ∧ ¬ hasTitle son procession) := by
  have company := the_company_named_in_the_objection_excludes_the_solitude_of_each_person_at_every_time father son spirit together solitary distinct third firstTwo both solitude
  have own : ∀ p n, bearer n = p → hasTitle p n := fun p n h => (proper p n).2 h.symm
  have exclude : ∀ p n q, bearer n = q → p ≠ q → ¬ hasTitle p n := fun p n q eq different claim => different (((proper p n).1 claim).trans eq)
  exact ⟨company.1,⟨own father paternity names.1,own son filiation names.2.1,own spirit procession names.2.2⟩,
    ⟨exclude son paternity father names.1 (Ne.symm distinct),exclude spirit paternity father names.1 third⟩,
    ⟨exclude father filiation son names.2.1 distinct,exclude spirit filiation son names.2.1 (Ne.symm other)⟩,
    exclude father procession spirit names.2.2 (Ne.symm third),exclude son procession spirit names.2.2 other⟩

/-- I.21. Augustine VI.9.10 frames the shared predication of the only true God as a possible rearrangement of John 17:3. Lombard writes that rearrangement into the reported wording of the Gospel and then explains the unmentioned Spirit as the peace. SCTA pll1d21c3-d1e3569. -/
theorem reading_the_one_true_god_of_both_named_persons_excludes_the_arian_inference_while_leaving_room_for_the_unnamed_spirit {Person : Type}
    (father son spirit : Person)
    (named understood trueGod : Person → Prop)
    (bondOf : Person → Person → Person → Prop)
    (names : named father ∧ named son)
    (silence : ¬ named spirit)
    (peace : bondOf spirit father son)
    (meaning : ∀ p x y, named x → named y → bondOf p x y → understood p)
    (commonReading : ∀ p, named p → trueGod p)
    (persons : father ≠ son) :
    (trueGod father ∧ trueGod son) ∧ ¬ (∀ p, trueGod p → p = father) ∧ (understood spirit ∧ ¬ named spirit) ∧ ¬ (∀ p, understood p → named p) := by
  have bond := an_unmentioned_person_can_be_understood_in_the_unity_named_by_john father son spirit named understood bondOf names.1 names.2 silence peace meaning
  have inSon := commonReading son names.2
  exact ⟨⟨commonReading father names.1,inSon⟩,fun restricts => persons (restricts son inSon).symm,⟨bond.1,silence⟩,bond.2⟩

/-- I.19. Maximinus denies that the Father, the simple unbegotten power, is composed. He calls the Father good, wise, merciful and powerful. Treating those true predications as proper parts contradicts his own denial. Augustine expressly distinguishes this internal criticism from his positive case for one nature in the three. SCTA pll1d19c6-d1e3509. -/
theorem maximinus_cannot_infer_proper_parts_from_plural_predications_without_dividing_his_own_simple_power {Name Power : Type}
    (father : Power)
    (goodness wisdom mercy might : Name)
    (applies properPart : Name → Power → Prop)
    (composed : Power → Prop)
    (names : applies goodness father ∧ applies wisdom father ∧ applies mercy father ∧ applies might father)
    (distinct : goodness ≠ wisdom)
    (simple : ¬ composed father)
    (composition : ∀ n p, properPart n p → composed p) :
    (applies goodness father ∧ applies wisdom father ∧ applies mercy father ∧ applies might father) ∧ (∀ n, ¬ properPart n father) ∧ (∃ n m, n ≠ m ∧ applies n father ∧ applies m father ∧ ¬ properPart n father ∧ ¬ properPart m father) ∧ ¬ (∀ n p, applies n p → properPart n p) := by
  have indivisible : ∀ n, ¬ properPart n father := fun n portion => simple (composition n father portion)
  exact ⟨names,indivisible,⟨goodness,wisdom,distinct,names.1,names.2.1,indivisible goodness,indivisible wisdom⟩,fun all => indivisible goodness (all goodness father names.1)⟩

/-- I.19. Augustine’s reply expressly adds indivisible deity, personal properties, and the perfection of each. The opponent’s admitted simple power first removes a proposed general inference. The plenitude premise is needed for the further claim about the persons. SCTA pll1d19c6-d1e3509. -/
theorem the_counterexample_from_the_fathers_names_and_the_positive_premise_of_each_persons_fullness_do_distinct_work {Person Perfection Name : Type}
    (father : Person)
    (goodness wisdom mercy might : Name)
    (names partOf : Name → Person → Prop)
    (composed : Person → Prop)
    (share : Person → Prop)
    (intrinsic : Perfection → Prop)
    (has : Person → Perfection → Prop)
    (predicateNames : names goodness father ∧ names wisdom father ∧ names mercy father ∧ names might father)
    (different : goodness ≠ wisdom)
    (simple : ¬ composed father)
    (composition : ∀ n x, partOf n x → composed x)
    (full : ∀ x f, intrinsic f → has x f)
    (onlyPart : ∀ x, share x → ∃ f, intrinsic f ∧ ¬ has x f) :
    (¬ (∀ n x, names n x → partOf n x)) ∧ (∀ x, ¬ share x) := by
  have concession := maximinus_cannot_infer_proper_parts_from_plural_predications_without_dividing_his_own_simple_power father goodness wisdom mercy might names partOf composed predicateNames different simple composition
  have entire := no_person_possesses_only_a_part share intrinsic has full onlyPart
  exact ⟨concession.2.2.2,entire⟩

/-- I.19. Against Maximinus II.10.2 requires one nature and the absence of disagreement for supreme unity. Its hypothetical tests distinguish two reasons for excluding it. The example of Paul and Apollos at II.22.1 is an argument about their shared humanity and a hypothetical lack of mutual love. SCTA pll1d19c6-d1e3477. -/
theorem augustines_two_tests_for_supreme_unity_distinguish_the_community_of_nature_from_agreement_of_wills {Case : Type}
    (sameNature consent oneByNature supreme : Case → Prop)
    (natural : ∀ c, oneByNature c ↔ sameNature c)
    (highest : ∀ c, supreme c ↔ (oneByNature c ∧ consent c)) :
    (∀ c, sameNature c → ¬ consent c → oneByNature c ∧ ¬ supreme c) ∧ (∀ c, ¬ sameNature c → ¬ oneByNature c ∧ ¬ supreme c) ∧ (∀ c, sameNature c → consent c → supreme c) := by
  refine ⟨?_,?_,?_⟩
  · intro c nature dispute
    exact ⟨(natural c).2 nature,fun h => dispute ((highest c).1 h).2⟩
  · intro c different
    have disjoint : ¬ oneByNature c := fun h => different ((natural c).1 h)
    exact ⟨disjoint,fun h => disjoint ((highest c).1 h).1⟩
  · exact fun c nature agreement => (highest c).2 ⟨(natural c).2 nature,agreement⟩

/-- I.19. Augustine counsels the hearer who does not yet comprehend spiritual magnitude to believe and pray to understand. Isaiah 7:9 is quoted with the Greek/Late Latin consequence concerning understanding, unlike the Vulgate’s endurance. The text allows a present believer still seeking understanding. SCTA pll1d19c6-d1e3477. -/
theorem the_exhortation_to_believe_and_seek_understanding_does_not_make_faith_sufficient_for_present_comprehension {Person : Type}
    (hearer : Person)
    (believes grasps seeks shouldPray : Person → Prop)
    (lit : believes hearer)
    (difficulty : ¬ grasps hearer)
    (isaiah : ∀ p, ¬ believes p → ¬ grasps p)
    (invitation : ∀ p, believes p → ¬ grasps p → seeks p ∧ shouldPray p) :
    (believes hearer ∧ ¬ grasps hearer ∧ seeks hearer ∧ shouldPray hearer) ∧ (∀ p, grasps p → ¬ ¬ believes p) ∧ ¬ (∀ p, believes p → grasps p) := by
  exact ⟨⟨lit,difficulty,invitation hearer lit difficulty⟩,fun p insight unbelief => isaiah p unbelief insight,fun automatic => difficulty (automatic hearer lit)⟩

/-- I.19. Three comparisons under one common divinity. SCTA pll1d19c1-d1e3480. -/
theorem one_common_divinity_excludes_a_person_earlier_in_duration_greater_in_magnitude_or_higher_in_power {Person Nature : Type}
    (nature : Person → Nature)
    (earlier greater stronger : Person → Person → Prop)
    (one : ∀ p q, nature p = nature q)
    (timeOrder : ∀ p q, earlier p q → nature p ≠ nature q)
    (magnitude : ∀ p q, greater p q → nature p ≠ nature q)
    (power : ∀ p q, stronger p q → nature p ≠ nature q) :
    ∀ p q, ¬ earlier p q ∧ ¬ greater p q ∧ ¬ stronger p q := by
  exact fun p q => ⟨fun h => timeOrder _ _ h (one _ _),fun h => magnitude _ _ h (one _ _),fun h => power _ _ h (one _ _)⟩

/-- I.19. Three scriptural descriptions and one divine reality. SCTA pll1d19c2-d1e3477. -/
theorem distinguishing_the_words_eternity_power_and_greatness_does_not_introduce_three_realities_in_the_divine_essence {Word Being : Type}
    (eternity greatness power : Word)
    (essence : Being)
    (denotes : Word → Being)
    (names : eternity ≠ greatness ∧ greatness ≠ power ∧ eternity ≠ power)
    (eternal : denotes eternity = essence)
    (great : denotes greatness = essence)
    (mighty : denotes power = essence) :
    (denotes eternity = denotes greatness ∧ denotes greatness = denotes power) ∧ (eternity ≠ power ∧ greatness ≠ power) ∧ ¬ (∀ x y, denotes x = denotes y → x = y) := by
  have first := eternal.trans great.symm
  have second := great.trans mighty.symm
  exact ⟨⟨first,second⟩,⟨names.2.2,names.2.1⟩,fun all => names.1 (all _ _ first)⟩

/-- I.19. Greatness is as common as the essence it names. SCTA pll1d19c2-d1e3480. -/
theorem the_divine_greatness_of_father_and_son_together_is_their_one_essence_under_another_description {Subject Value : Type}
    (father son both : Subject)
    (essence greatness : Subject → Value)
    (identify : ∀ p, greatness p = essence p)
    (shared : essence father = essence son ∧ essence both = essence father) :
    greatness father = greatness son ∧ greatness both = greatness father ∧ greatness both = greatness son := by
  have same := (identify father).trans (shared.1.trans (identify son).symm)
  have together := (identify both).trans (shared.2.trans (identify father).symm)
  exact ⟨same,together,together.trans same⟩

/-- I.19. Whole divinity in each person and the single subject of incarnation. SCTA pll1d19c3-d1e3483. -/
theorem a_whole_nature_in_each_hypostasis_allows_one_person_to_assume_humanity_without_the_other_two_doing_so {Person Perfection : Type}
    (father son : Person)
    (properShare assumesHumanity : Person → Prop)
    (intrinsic : Perfection → Prop)
    (possesses : Person → Perfection → Prop)
    (full : ∀ p x, intrinsic x → possesses p x)
    (partCondition : ∀ p, properShare p → ∃ x, intrinsic x ∧ ¬ possesses p x)
    (incarnation : assumesHumanity son ∧ ¬ assumesHumanity father) :
    (∀ p, ¬ properShare p) ∧ son ≠ father ∧ ¬ (∀ p q, ¬ properShare p → ¬ properShare q → (assumesHumanity p ↔ assumesHumanity q)) := by
  have entire := no_person_possesses_only_a_part properShare intrinsic possesses full partCondition
  exact ⟨entire,fun same => incarnation.2 (same ▸ incarnation.1),fun all => incarnation.2 ((all son father (entire _) (entire _)).1 incarnation.1)⟩

/-- I.19. What the failure of a bodily comparison establishes. SCTA pll1d19c4-d1e3503. -/
theorem failure_to_supply_a_bodily_example_of_reciprocal_indwelling_cannot_exclude_the_revealed_nonbodily_case {Case : Type}
    (indwelling : Case)
    (bodilyExample revealed possible : Case → Prop)
    (noExample : ¬ bodilyExample indwelling)
    (john : revealed indwelling)
    (warrant : ∀ c, revealed c → possible c) :
    possible indwelling ∧ ¬ (∀ c, possible c → bodilyExample c) ∧ ¬ (∀ c, ¬ bodilyExample c → ¬ possible c) := by
  have possibility := warrant _ john
  exact ⟨possibility,fun test => noExample (test _ possibility),fun test => test _ noExample possibility⟩

/-- I.19. Why adding persons can supply no missing perfection. SCTA pll1d19c4-d1e3681. -/
theorem the_absence_of_room_for_growth_excludes_an_increase_when_other_perfect_persons_are_counted {Person Group Perfection : Type}
    (single : Person)
    (group : Group)
    (intrinsic : Perfection → Prop)
    (has : Person → Perfection → Prop)
    (greater : Group → Person → Prop)
    (complete : ∀ p x, intrinsic x → has p x)
    (increase : ∀ g p, greater g p → ∃ x, intrinsic x ∧ ¬ has p x) :
    ¬ greater group single ∧ (∀ g p, ¬ greater g p) := by
  have excluded : ∀ g p, ¬ greater g p := by
    intro g p claim
    obtain ⟨x,isPerfection,missing⟩ := increase g p claim
    exact missing (complete p x isPerfection)
  exact ⟨excluded _ _,excluded⟩

/-- I.19. The horses counted under generic and specific names. SCTA pll1d19c7-d1e3482. -/
theorem the_three_horses_test_turns_the_generic_and_specific_names_into_the_same_number_of_counted_individuals {Case : Type}
    (horses divine : Case)
    (speciesCount genusCount : Case → Nat)
    (underGenus : Case → Prop)
    (horsesCase : underGenus horses ∧ speciesCount horses = 3)
    (countRule : ∀ c, underGenus c → genusCount c = speciesCount c)
    (confession : speciesCount divine = 3 ∧ genusCount divine = 1) :
    genusCount horses = 3 ∧ ¬ underGenus divine := by
  have equine := (countRule _ horsesCase.1).trans horsesCase.2
  refine ⟨equine,?_⟩
  intro model
  have bad : (1 : Nat) = 3 := confession.2.symm.trans ((countRule _ model).trans confession.1)
  contradiction

/-- I.19. Abraham, Isaac and Jacob as a test of the second proposal. SCTA pll1d19c7-d1e3502. -/
theorem the_patriarchs_test_distinguishes_three_individual_humans_from_three_persons_sharing_one_divine_existence {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (threeIndividuals : Prop)
    (distinction : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (one : nature father = nature son ∧ nature son = nature spirit)
    (analogy : threeIndividuals → ∀ p q, p ≠ q → nature p ≠ nature q) :
    (father ≠ spirit ∧ nature father = nature spirit) ∧ ¬ threeIndividuals := by
  have cannot := enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures father son nature distinction.1 one.1
  exact ⟨⟨distinction.2.2,one.1.trans one.2⟩,fun model => cannot (analogy model)⟩

/-- I.19. The one particular animal and the proposed species of a single essence. SCTA pll1d19c7-d1e3536. -/
theorem the_single_numerical_essence_cannot_be_a_genus_partitioned_into_the_three_persons_as_its_species {Subject Species : Type}
    (oneEssence animal : Subject)
    (fatherKind sonKind : Species)
    (numericalOne : Subject → Prop)
    (hasSpecies : Subject → Species → Prop)
    (proposed : Prop)
    (singular : numericalOne oneEssence ∧ numericalOne animal)
    (instanceRule : ∀ x a b, numericalOne x → hasSpecies x a → hasSpecies x b → a = b)
    (different : fatherKind ≠ sonKind)
    (hypothesis : proposed → hasSpecies oneEssence fatherKind ∧ hasSpecies oneEssence sonKind) :
    ¬ proposed ∧ ¬ (hasSpecies animal fatherKind ∧ hasSpecies animal sonKind) := by
  exact ⟨fun h => different (instanceRule _ _ _ singular.1 (hypothesis h).1 (hypothesis h).2),fun h => different (instanceRule _ _ _ singular.2 h.1 h.2)⟩

/-- I.19. Three people of the same bodily temper and disposition. SCTA pll1d19c9-d1e3477. -/
theorem the_equality_of_bodily_constitution_and_disposition_does_not_make_three_humans_equal_in_magnitude_to_one {Case : Type}
    (human divine : Case)
    (one pair : Case → Nat)
    (sharedConstitution : Case → Prop)
    (exemplars : sharedConstitution human ∧ one human + 1 ≤ pair human)
    (divineEquality : pair divine = one divine)
    (applied : sharedConstitution divine → one divine + 1 ≤ pair divine) :
    sharedConstitution human ∧ ¬ sharedConstitution divine ∧ human ≠ divine := by
  have noModel := the_gold_statue_model_requires_an_increase_absent_from_divine_greatness (one divine) (pair divine) (sharedConstitution divine) divineEquality applied
  exact ⟨exemplars.1,noModel,fun eq => noModel (eq ▸ exemplars.1)⟩

/-- I.19. Four temporal analogies and the premises that distinguish them. SCTA pll1d19c9-d1e3496. -/
theorem the_four_excluded_analogies_fail_for_distinct_reasons_of_counting_or_addition {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (material likeness genus species : Prop)
    (larger : Prop)
    (unity : nature father = nature son)
    (distinct : father ≠ son)
    (magnitude : ¬ larger)
    (adding : (material ∨ likeness) → larger)
    (counting : (genus ∨ species) → ∀ x y, nature x = nature y → x = y) :
    ¬ (material ∨ likeness) ∧ ¬ (genus ∨ species) ∧ ¬ (material ∨ likeness ∨ genus ∨ species) := by
  have counts := divine_nature_does_not_count_persons_as_individual_natures father son nature distinct unity
  have first := fun h => magnitude (adding h)
  have second := fun h => counts (counting h)
  refine ⟨first,second,?_⟩
  rintro (m | l | g | s)
  · exact first (Or.inl m)
  · exact first (Or.inr l)
  · exact second (Or.inl g)
  · exact second (Or.inr s)

/-- I.19. The common predication available to both authorities. SCTA pll1d19c9-d1e3551. -/
theorem agreement_about_who_is_named_god_leaves_open_the_question_whether_the_persons_are_separate_instances {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (calledGod : Person → Prop)
    (commonName : calledGod father ∧ calledGod son)
    (persons : father ≠ son)
    (one : nature father = nature son) :
    (calledGod father ∧ calledGod son) ∧ ¬ (∀ p q, calledGod p → calledGod q → p ≠ q → nature p ≠ nature q) := by
  exact ⟨commonName,fun all => all _ _ commonName.1 commonName.2 persons one⟩

/-- I.19. Counting one, two and three without counting divine natures. SCTA pll1d19c10-d1e3492. -/
theorem the_three_can_be_distinguished_in_a_count_without_contributing_three_distinct_natures_to_it {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (distinction : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (unity : nature father = nature son ∧ nature son = nature spirit) :
    (son ≠ father ∧ ¬ (spirit = father ∨ spirit = son)) ∧ (nature father = nature son ∧ nature father = nature spirit) ∧ ¬ (∀ a b, a ≠ b → nature a ≠ nature b) := by
  have counted := enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures father son nature distinction.1 unity.1
  exact ⟨⟨Ne.symm distinction.1,fun alternatives => alternatives.elim (Ne.symm distinction.2.2) (Ne.symm distinction.2.1)⟩,⟨unity.1,unity.1.trans unity.2⟩,counted⟩

/-- I.19. Neither a group nor a single person exceeds the other in greatness. SCTA pll1d19c11-d1e3515. -/
theorem an_equal_truth_of_being_across_all_the_counted_persons_gives_both_directions_of_equality_in_greatness {Subject : Type}
    (group single : Subject)
    (greater truer : Subject → Subject → Prop)
    (truthOf : Subject → Subject)
    (byTruth : ∀ x y, greater x y → truer x y)
    (strict : ∀ x y, truer x y → truthOf x ≠ truthOf y)
    (oneTruth : truthOf group = truthOf single) :
    ¬ greater group single ∧ ¬ greater single group := by
  exact ⟨divine_greatness_does_not_add_across_persons group single greater truer truthOf byTruth strict oneTruth,divine_greatness_does_not_add_across_persons single group greater truer truthOf byTruth strict oneTruth.symm⟩

/-- I.19. Why trine and triple have different consequences. SCTA pll1d19c12-d1e3482. -/
theorem the_numeric_qualification_trine_is_compatible_with_equal_greatness_while_triple_as_an_additive_description_is_not {Person : Type}
    (father son spirit : Person)
    (triple larger truer : Prop)
    (three : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (measure : larger → truer)
    (one : ¬ truer)
    (additive : triple → larger) :
    (father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) ∧ ¬ triple ∧ ¬ ((father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) → triple) := by
  have ruledOut := an_increase_in_divine_greatness_would_require_more_truth_of_being larger truer triple measure one additive
  exact ⟨three,ruledOut.2,fun inference => ruledOut.2 (inference three)⟩

/-- I.19. Each in each and the whole in each. SCTA pll1d19c12-d1e3511. -/
theorem complete_mutual_indwelling_has_no_spatial_boundary_which_would_limit_a_person_to_only_one_of_the_others {Person Nature : Type}
    (nature : Person → Nature)
    (inPerson : Person → Person → Prop)
    (whole : ∀ x y, nature x = nature y)
    (presence : ∀ x y, nature x = nature y → inPerson x y) :
    (∀ x y, inPerson x y ∧ inPerson y x) ∧ (∀ x, (∀ y, inPerson y x) ∧ (∀ y, inPerson x y)) := by
  have inside := fun x y => presence x y (whole x y)
  exact ⟨fun x y => ⟨inside x y,inside y x⟩,fun x => ⟨fun y => inside y x,fun y => inside x y⟩⟩

/-- I.20. Does the power of the three increase when they are counted together?. SCTA pll1d20c1-d1e3480. -/
theorem every_work_possible_for_father_and_son_together_is_within_the_power_received_by_the_spirit {Work : Type}
    (father son spirit pair three : Work → Prop)
    (proceeds : ∀ w, father w → spirit w)
    (born : ∀ w, father w → son w)
    (almighty : ∀ w, father w) :
    ¬ (∃ w, pair w ∧ ¬ spirit w) ∧ ¬ (∃ w, three w ∧ (¬ father w ∨ ¬ son w ∨ ¬ spirit w)) := by
  constructor
  · rintro ⟨w, _, lacks⟩
    exact lacks (proceeds w (almighty w))
  · rintro ⟨w, _, lacks⟩
    rcases lacks with lacks | lacks | lacks
    · exact lacks (almighty w)
    · exact lacks (born w (almighty w))
    · exact lacks (proceeds w (almighty w))

/-- I.20. When receiving excludes inequality. SCTA pll1d20c2-d1e3477. -/
theorem a_recipient_who_receives_all_the_donors_natural_perfections_is_unlike_a_needy_recipient_who_still_lacks_one {Good : Type}
    (possessed shared needed essential : Good → Prop)
    (item : Good)
    (intrinsic : ∀ g, possessed g → essential g)
    (allThings : ∀ g, essential g → possessed g → shared g)
    (given : possessed item)
    (want : ¬ needed item) :
    ¬ (∃ g, possessed g ∧ ¬ shared g) ∧ (∃ g, shared g ∧ ¬ needed g) := by
  exact ⟨the_son_lacks_no_essential_power possessed shared essential intrinsic allThings,⟨item,allThings item (intrinsic item given) given,want⟩⟩

/-- I.20. Two Johannine tests of the claim about power. SCTA pll1d20c3-d1e3477. -/
theorem the_two_scriptural_tests_of_a_supposed_surplus_in_the_fathers_power_use_distinct_middle_terms {Good Work : Type}
    (fatherHas sonHas essential : Good → Prop)
    (fatherDoes sonDoes sonCan : Work → Prop)
    (intrinsic : ∀ g, fatherHas g → essential g)
    (allThings : ∀ g, essential g → fatherHas g → sonHas g)
    (sameWorks : ∀ w, fatherDoes w → sonDoes w)
    (ability : ∀ w, sonDoes w → sonCan w) :
    ¬ (∃ g, fatherHas g ∧ ¬ sonHas g) ∧ ¬ (∃ w, fatherDoes w ∧ ¬ sonCan w) := by
  refine ⟨the_son_lacks_no_essential_power fatherHas sonHas essential intrinsic allThings,?_⟩
  rintro ⟨w,work,unable⟩
  exact unable (ability w (sameWorks w work))

/-- I.20. What Augustine concedes about receiving. SCTA pll1d20c3-d1e3498. -/
theorem being_begotten_and_communicating_the_whole_substance_explain_why_the_son_receives_what_the_father_has_from_no_one {Person Good : Type}
    (father son : Person)
    (power : Good)
    (begets : Person → Person → Prop)
    (belongs : Person → Good → Prop)
    (gives : Person → Person → Good → Prop)
    (birth : begets father son)
    (underived : ∀ p, ¬ begets p father)
    (property : belongs father power)
    (transfer : ∀ p q g, begets p q → belongs p g → gives p q g)
    (byBirth : ∀ p, gives p father power → begets p father) :
    gives father son power ∧ ¬ (∃ p, gives p father power) := by
  exact ⟨transfer father son power birth property,fun ⟨p,h⟩ => underived p (byBirth p h)⟩

/-- I.20. Why the smaller gift is excluded. SCTA pll1d20c3-d1e3512. -/
theorem the_dilemma_about_equal_or_lesser_power_is_decided_by_omnipotence_among_the_fathers_possessions {Good : Type}
    (omnipotence : Good)
    (fatherHas sonHas essential : Good → Prop)
    (equal lesser : Prop)
    (intrinsic : ∀ g, fatherHas g → essential g)
    (allThings : ∀ g, essential g → fatherHas g → sonHas g)
    (full : fatherHas omnipotence)
    (alternatives : equal ∨ lesser)
    (loss : lesser → ¬ sonHas omnipotence) :
    sonHas omnipotence ∧ equal ∧ ¬ lesser := by
  have receives := allThings omnipotence (intrinsic omnipotence full) full
  have excluded := fun h => loss h receives
  exact ⟨receives,alternatives.resolve_right excluded,excluded⟩

/-- I.20. The Son’s full form and the Spirit’s equality. SCTA pll1d20c3-d1e3525. -/
theorem generation_with_the_full_form_and_procession_with_the_same_power_yield_two_distinct_equality_comparisons {Power : Type}
    (father son spirit : Power)
    (able refuses envious : Prop)
    (shortfall : son ≠ father → ¬ able ∨ refuses)
    (almighty : able)
    (motive : refuses → envious)
    (good : ¬ envious)
    (procession : spirit = father) :
    son = father ∧ spirit = father ∧ spirit = son := by
  have equal := unequal_generation_would_imply_weakness_or_envy able refuses envious (son = father) shortfall almighty motive good
  exact ⟨equal,procession,procession.trans equal.symm⟩

/-- I.20. The limit of the human father’s analogy. SCTA pll1d20c3-d1e3554. -/
theorem the_human_fathers_preference_for_a_better_son_stops_at_equality_where_nothing_better_is_possible
    (superior equal lesser delay unable refusal envy : Prop)
    (alternatives : superior ∨ equal ∨ lesser)
    (highest : ¬ superior)
    (shortfall : lesser → delay ∨ unable ∨ refusal)
    (eternal : ¬ delay)
    (almighty : ¬ unable)
    (reluctance : refusal → envy)
    (good : ¬ envy) :
    equal ∧ ¬ superior ∧ ¬ lesser := by
  have excluded : ¬ lesser := by
    intro h
    rcases shortfall h with later | lacks | refuses
    · exact eternal later
    · exact almighty lacks
    · exact good (reluctance refuses)
  exact ⟨(alternatives.resolve_left highest).resolve_right excluded,highest,excluded⟩

/-- I.20. An order of origin without priority in time or degree. SCTA pll1d20c3-d1e3586. -/
theorem the_origin_which_places_the_son_from_the_father_imposes_neither_a_later_beginning_nor_a_different_degree {Person Power Time : Type}
    (father son : Person)
    (fromPerson : Person → Person → Prop)
    (degree : Person → Power)
    (beginning : Person → Time)
    (birth : fromPerson son father)
    (underived : ¬ fromPerson father son)
    (onePower : degree son = degree father)
    (coeternal : beginning son = beginning father) :
    ¬ (∀ p q, fromPerson p q → degree p ≠ degree q) ∧ ¬ (∀ p q, fromPerson p q → beginning p ≠ beginning q) := by
  have power := asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin father son fromPerson degree birth underived onePower
  exact ⟨power.2,fun divide => divide son father birth coeternal⟩

/-- I.21. Why the original comparison can be made in company. SCTA pll1d21c1-d1e3477. -/
theorem the_comparison_of_one_with_three_uses_a_common_measure_and_does_not_require_the_single_person_to_exist_apart {Subject Person Time : Type}
    (group single : Subject)
    (father son : Person)
    (greater truer : Subject → Subject → Prop)
    (truthOf : Subject → Subject)
    (withAt : Person → Person → Time → Prop)
    (byTruth : ∀ x y, greater x y → truer x y)
    (strict : ∀ x y, truer x y → truthOf x ≠ truthOf y)
    (oneTruth : truthOf group = truthOf single)
    (distinct : son ≠ father)
    (company : ∀ t, withAt father son t) :
    (¬ greater group single ∧ ¬ greater single group) ∧ ¬ (∃ t, ∀ p, withAt father p t → p = father) := by
  have scale := an_equal_truth_of_being_across_all_the_counted_persons_gives_both_directions_of_equality_in_greatness group single greater truer truthOf byTruth strict oneTruth
  exact ⟨scale,fun ⟨t,alone⟩ => distinct (alone son (company t))⟩

/-- I.21. Two placements of the exclusive in a disputed expression. SCTA pll1d21c2-d1e3529. -/
theorem the_exclusive_can_deny_other_divine_natures_without_saying_that_only_the_father_is_divine {Person Nature : Type}
    (father son : Person)
    (oneNature : Nature)
    (paternal divine : Person → Prop)
    (divinity : Nature → Prop)
    (nature : Person → Nature)
    (fatherhood : ∀ p, paternal p → p = father)
    (distinct : son ≠ father)
    (deity : divine son)
    (one : ∀ n, divinity n ↔ n = oneNature)
    (shared : nature father = oneNature ∧ nature son = oneNature) :
    ¬ (∀ p, divine p → p = father) ∧ (divinity (nature father) ∧ divinity (nature son)) ∧ (∀ n, divinity n → n = oneNature) := by
  have scope := alone_restricts_paternity_differently_from_divinity father son paternal divine fatherhood distinct deity
  exact ⟨scope.2,⟨(one _).2 shared.1,(one _).2 shared.2⟩,fun n => (one n).1⟩

/-- I.21. Speaking in one’s own words and interpreting an authority. SCTA pll1d21c2-d1e3504. -/
theorem the_scholastic_reservation_about_authoritative_wording_tracks_the_occasion_of_speech_as_well_as_its_sense {Occasion : Type}
    (own cited : Occasion)
    (authoritative avoids interprets : Occasion → Prop)
    (restricts : Occasion → Prop)
    (usage : ¬ authoritative own)
    (source : authoritative cited)
    (restraint : ∀ occasion, ¬ authoritative occasion → avoids occasion)
    (exposition : ∀ occasion, authoritative occasion → interprets occasion)
    (common : ∀ occasion, interprets occasion → ¬ restricts occasion) :
    avoids own ∧ interprets cited ∧ ¬ restricts cited ∧ own ≠ cited := by
  exact ⟨restraint own usage,exposition cited source,common cited (exposition cited source),fun h => usage (h ▸ source)⟩

/-- I.21. Who is understood by the exclusive divine names?. SCTA pll1d21c2-d1e3541. -/
theorem shared_natural_perfections_exclude_restricting_the_scriptural_titles_to_one_person {Person Nature Title : Type}
    (father son spirit : Person)
    (power wisdom invisibility immortality : Title)
    (nature : Person → Nature)
    (applies : Title → Nature → Prop)
    (titles : applies power (nature father) ∧ applies wisdom (nature father) ∧ applies invisibility (nature father) ∧ applies immortality (nature father))
    (shared : nature son = nature father ∧ nature spirit = nature father)
    (persons : son ≠ father) :
    ∀ title, (title = power ∨ title = wisdom ∨ title = invisibility ∨ title = immortality) → ((applies title (nature son) ∧ applies title (nature spirit)) ∧ ¬ (∀ p, applies title (nature p) → p = father)) := by
  intro title listed
  have first : applies title (nature father) := by
    rcases listed with h | h | h | h
    · exact h ▸ titles.1
    · exact h ▸ titles.2.1
    · exact h ▸ titles.2.2.1
    · exact h ▸ titles.2.2.2
  have second : applies title (nature son) := shared.1 ▸ first
  exact ⟨⟨second,shared.2 ▸ first⟩,fun sole => persons (sole son second)⟩

/-- I.21. The letter to Maximus and the object of divine worship. SCTA pll1d21c2-d1e3598. -/
theorem the_worship_rendered_to_each_person_supplies_a_test_of_the_claim_that_divine_worship_is_owed_to_one_person_alone {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (worshipped : Person → Prop)
    (honor : worshipped father ∧ worshipped son ∧ worshipped spirit)
    (first : father ≠ son)
    (third : spirit ≠ father)
    (one : nature father = nature son ∧ nature son = nature spirit) :
    ¬ (∀ p, worshipped p → p = father) ∧ ¬ (∀ p, worshipped p → p = son) ∧ ¬ (∀ p, worshipped p → p = spirit) ∧ nature father = nature spirit := by
  exact ⟨fun h => first (h son honor.2.1).symm,fun h => first (h father honor.1),fun h => third (h father honor.1).symm,one.1.trans one.2⟩

/-- I.21. The only wise God and the wisdom received by a creature. SCTA pll1d21c2-d1e3598. -/
theorem a_saint_can_be_wise_by_participation_while_the_only_divine_nature_is_wise_of_itself {Being : Type}
    (god creature : Being)
    (ownWise receivedWise wise : Being → Prop)
    (intrinsic : ownWise god)
    (gift : receivedWise creature)
    (possesses : ∀ x, ownWise x ∨ receivedWise x → wise x)
    (unique : ∀ x, ownWise x → x = god)
    (distinct : creature ≠ god) :
    wise god ∧ wise creature ∧ ¬ ownWise creature ∧ ¬ (∀ x, wise x → x = god) := by
  have participates := possesses creature (Or.inr gift)
  exact ⟨possesses god (Or.inl intrinsic),participates,fun h => distinct (unique creature h),fun all => distinct (all creature participates)⟩

/-- I.21. Which companions does the word alone exclude?. SCTA pll1d21c3-d1e3504. -/
theorem the_presence_of_both_a_holy_spirit_and_a_human_soul_adds_no_further_god_to_the_trinity {Being : Type}
    (trinity angel soul : Being)
    (divine : Being → Prop)
    (withBeing : Being → Being → Prop)
    (onlyGod : ∀ x, divine x → x = trinity)
    (companions : withBeing angel trinity ∧ withBeing soul trinity)
    (distinct : angel ≠ trinity ∧ soul ≠ trinity) :
    (∃ x, withBeing x trinity ∧ ¬ divine x) ∧ (¬ divine angel ∧ ¬ divine soul) ∧ (∀ x, x ≠ trinity → ¬ divine x) := by
  have company := the_trinity_can_be_the_only_god_while_accompanied_by_a_saint trinity angel divine withBeing onlyGod companions.1 distinct.1
  have outside := fun x (different : x ≠ trinity) (h : divine x) => different (onlyGod x h)
  exact ⟨company,⟨outside angel distinct.1,outside soul distinct.2⟩,outside⟩

end Lombard
