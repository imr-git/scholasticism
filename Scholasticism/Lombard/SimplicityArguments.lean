import Scholasticism.Lombard.PersonalPowerArguments
namespace Lombard

/-- I.8.1, De hoc Augustinus. Time-indexed predications report the same unbroken existence. -/
theorem eternal_existence_excludes_an_earlier_or_later_absence {Time : Type}
    (past present future : Time)
    (existsAt : Time → Prop)
    (always : ∀ t, existsAt t) :
    (existsAt past ∧ existsAt present ∧ existsAt future) ∧ ¬ (∃ t, ¬ existsAt t) := by
  refine ⟨⟨always past, always present, always future⟩, ?_⟩
  rintro ⟨t, absent⟩
  exact absent (always t)

/-- I.8.2, Quae sit vera immortalitas. Enduring life and inability to change have different extensions. -/
theorem an_immortal_soul_in_one_sense_can_still_change_in_affection {Being : Type}
    (soul : Being)
    (livesOn variesInAffection strictlyImmortal : Being → Prop)
    (life : livesOn soul)
    (change : variesInAffection soul)
    (unchangeable : ∀ b, strictlyImmortal b → ¬ variesInAffection b) :
    ∃ b, livesOn b ∧ ¬ strictlyImmortal b := by
  exact ⟨soul, life, fun h => unchangeable soul h change⟩

/-- I.8.4, Hic de corporali creatura. Independent variation distinguishes two bodily determinations. -/
theorem unchanged_figure_with_changed_color_excludes_functional_identity {State Figure Color : Type}
    (before after : State)
    (figure : State → Figure)
    (color : State → Color)
    (stable : figure before = figure after)
    (changed : color before ≠ color after) :
    ¬ (∀ s t, figure s = figure t → color s = color t) := by
  intro dependence
  exact changed (dependence before after stable)

/-- I.8.4, Hic de spirituali creatura. Variable affection distinguishes the soul from absolute simplicity. -/
theorem spatial_indivisibility_does_not_imply_absolute_simplicity {Being : Type}
    (soul : Being)
    (unextended varied simple : Being → Prop)
    (lacksBulk : unextended soul)
    (affection : varied soul)
    (uniform : ∀ b, simple b → ¬ varied b) :
    ∃ b, unextended b ∧ ¬ simple b := by
  exact ⟨soul, lacksBulk, fun h => uniform soul h affection⟩

/-- I.8.6–7. A strict underlying subject would have an inhering accident. -/
theorem absence_of_accidents_excludes_substance_in_the_subject_sense {Being Accident : Type}
    (god : Being)
    (subject : Being → Prop)
    (inheres : Accident → Being → Prop)
    (strictSense : ∀ b, subject b → (∃ a, inheres a b))
    (simplicity : ∀ a, ¬ inheres a god) :
    ¬ subject god := by
  intro holds
  obtain ⟨a, present⟩ := strictSense god holds
  exact simplicity a present

/-- I.8.8, Et cum tantae. The Father has the Son relationally without being the Son. -/
theorem personal_having_is_an_exception_to_identity_of_haver_and_had {Person : Type}
    (father son : Person)
    (hasRelative : Person → Person → Prop)
    (relation : hasRelative father son)
    (distinction : father ≠ son) :
    ¬ (∀ a b, hasRelative a b → a = b) := by
  intro transfer
  exact distinction (transfer father son relation)

/-- I.8 c.2, SCTA pll1d8c2-d1e3625 and pll1d8c2-d1e3645. Augustine distinguishes a changing work and its immutable cause. -/
theorem a_temporal_effect_does_not_force_a_change_in_its_divine_maker {Being : Type}
    (maker creation : Being)
    (actsOn : Being → Being → Prop)
    (changes immutable : Being → Prop)
    (creates : actsOn maker creation)
    (effect : changes creation)
    (divine : immutable maker)
    (immutableRule : ∀ x, immutable x → ¬ changes x) :
    ¬ (∀ agent effectObject, actsOn agent effectObject → changes effectObject → changes agent) := by
  intro transfer
  exact immutableRule maker divine (transfer maker creation creates effect)

/-- I.8 c.2. Augustine distinguishes an immortality of immutable nature from the rational creature’s received confirmation. SCTA pll1d8c2-d1e3593. -/
theorem a_confirmed_angel_can_receive_immunity_from_sin_without_having_it_by_original_nature {Being : Type}
    (god angel : Being)
    (byNature byGrace canSinOriginally : Being → Prop)
    (divine : byNature god)
    (mutability : canSinOriginally angel)
    (essential : ∀ x, byNature x → ¬ canSinOriginally x)
    (confirmation : byGrace angel) :
    ¬ byNature angel ∧ byGrace angel ∧ god ≠ angel := by
  have excluded : ¬ byNature angel := fun nature => essential angel nature mutability
  exact ⟨excluded, confirmation, fun same => excluded (same ▸ divine)⟩

/-- I.8. The Latin distinguishes the soul’s presence whole in bodily parts from the spatial location of the sensed event. SCTA pll1d8c4-d1e3475. -/
theorem the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part {Part Event : Type}
    (point elsewhere : Part)
    (impression : Event)
    (wholeSoulPresent : Part → Prop)
    (occurs : Part → Event → Prop)
    (perceivedByWhole : Event → Prop)
    (presence : ∀ region, wholeSoulPresent region)
    (localEffect : occurs point impression)
    (limited : ¬ occurs elsewhere impression)
    (sensation : ∀ region e, wholeSoulPresent region → occurs region e → perceivedByWhole e) :
    perceivedByWhole impression ∧ ¬ (∀ region, occurs region impression) ∧ point ≠ elsewhere := by
  exact ⟨sensation point impression (presence point) localEffect, fun pervasive => limited (pervasive elsewhere), fun equal => limited (equal ▸ localEffect)⟩

/-- I.8. Augustine argues from universal creaturely mutability after the discussion of varying affections. SCTA pll1d8c4-d1e3475. -/
theorem the_universal_mutability_of_creatures_excludes_absolute_simplicity_even_in_an_unextended_creature {Being : Type}
    (soul : Being)
    (created mutable simple unextended : Being → Prop)
    (creation : created soul)
    (uncorporeal : unextended soul)
    (change : ∀ x, created x → mutable x)
    (simplicity : ∀ x, simple x → ¬ mutable x) :
    (∀ x, created x → ¬ simple x) ∧ (unextended soul ∧ ¬ simple soul) := by
  have limitation : ∀ x, created x → ¬ simple x := fun x c s => simplicity x s (change x c)
  exact ⟨limitation, uncorporeal, limitation soul creation⟩

/-- I.8. Context of the authority. Hilary VII.10–11 contrasts the naming of Moses with the name God as predicated of the Word in John 1:1. Lombard receives the passage in his account of divine being. SCTA pll1d8c1-d1e3594. -/
theorem a_divine_name_bestowed_on_moses_does_not_reduce_the_words_divinity_by_birth_to_a_bestowed_title {Bearer : Type}
    (moses word : Bearer)
    (calledGod byNature byAppellation bornOfDivineNature : Bearer → Prop)
    (twoNames : calledGod moses ∧ calledGod word)
    (commission : byAppellation moses)
    (merelyGiven : ∀ x, byAppellation x → ¬ byNature x)
    (generation : bornOfDivineNature word)
    (properName : ∀ x, bornOfDivineNature x → byNature x) :
    (calledGod moses ∧ ¬ byNature moses) ∧ (calledGod word ∧ byNature word ∧ ¬ byAppellation word) ∧ ¬ (∀ x, calledGod x → byAppellation x) := by
  have natural := properName word generation
  have notTitle : ¬ byAppellation word := fun h => merelyGiven word h natural
  exact ⟨⟨twoNames.1, merelyGiven moses commission⟩, ⟨twoNames.2, natural, notTitle⟩, fun general => notTitle (general word twoNames.2)⟩

/-- I.8. Lombard’s formulation moves from subsisting being to divine existence as incapable of the variation a separable accident would introduce. The test of separability does not establish an unrestricted essence–existence identity by itself. SCTA pll1d8c1-d1e3594. -/
theorem lombards_appeal_to_subsisting_being_excludes_a_separable_mode_of_divine_existence {Stage Feature : Type}
    (being : Feature)
    (present : Stage → Feature → Prop)
    (separable subsistent : Feature → Prop)
    (subsistence : subsistent being)
    (character : ∀ q, subsistent q → (∀ t, present t q))
    (stability : ∀ s t q, present s q → present t q)
    (separation : ∀ q, separable q → (∃ s t, present s q ∧ ¬ present t q)) :
    (subsistent being ∧ (∀ t, present t being) ∧ ¬ separable being) ∧ ¬ (∃ t, ¬ present t being) := by
  have excluded := immutable_being_has_no_separable_accident present separable stability separation
  have all := character being subsistence
  exact ⟨⟨subsistence, all, excluded being⟩, fun absent => by obtain ⟨t, missing⟩ := absent; exact missing (all t)⟩

/-- I.8. Augustine combines the simplicity of the Spirit’s hearing, knowing and being with origin by procession. The future hearing in John 16:13 implies neither prior ignorance nor a newly acquired source. SCTA pll1d8c1-d1e3549. -/
theorem the_spirits_hearing_in_the_future_tense_shares_the_origin_and_the_unbroken_duration_of_divine_knowledge {Time Aspect Source : Type}
    (past present future : Time)
    (hearing knowledge being : Aspect)
    (principle : Source)
    (held : Time → Aspect → Prop)
    (origin : Aspect → Source)
    (meaning : hearing = knowledge)
    (simple : knowledge = being)
    (procession : origin being = principle)
    (eternal : ∀ t, held t being) :
    (origin hearing = principle ∧ origin knowledge = principle) ∧ (held past hearing ∧ held present hearing ∧ held future hearing) ∧ ¬ (∃ t, ¬ held t knowledge) := by
  have unbroken := eternal_existence_excludes_an_earlier_or_later_absence past present future (fun t => held t being) eternal
  simpa [meaning, simple] using And.intro (And.intro procession procession) unbroken

/-- I.8. James 1:17 and Psalm 101:27–28 place variation in the heavens alongside constancy in their maker. Augustine’s causal distinction explains the two predicates. Compare pll1d8c2-d1e3539. SCTA pll1d8c2-d1e3554. -/
theorem the_psalms_changing_heavens_and_jamess_unchanging_giver_distinguish_effect_and_agent {Being : Type}
    (god heavens : Being)
    (changes immutable : Being → Prop)
    (actsOn : Being → Being → Prop)
    (address : actsOn god heavens)
    (psalm : changes heavens)
    (james : immutable god)
    (fixed : ∀ x, immutable x → ¬ changes x) :
    (changes heavens ∧ ¬ changes god) ∧ god ≠ heavens ∧ ¬ (∀ x y, actsOn x y → changes y → changes x) := by
  have causal := a_temporal_effect_does_not_force_a_change_in_its_divine_maker god heavens actsOn changes immutable address psalm james fixed
  have constant := fixed god james
  exact ⟨⟨psalm, constant⟩, fun eq => constant (eq.symm ▸ psalm), causal⟩

/-- I.8. The opening criterion excludes divisions into different parts. The ensuing argument applies it to the corporeal whole and a smaller constituent. The ordering of their magnitudes supplies the distinction independently of color or shape. SCTA pll1d8c3-d1e3475. -/
theorem the_size_of_the_whole_and_a_smaller_constituent_exclude_the_strict_simplicity_of_a_body {Thing : Type}
    (body constituent : Thing)
    (partOf : Thing → Thing → Prop)
    (size : Thing → Nat)
    (simple : Thing → Prop)
    (belongs : partOf constituent body)
    (smaller : size constituent < size body)
    (criterion : ∀ x y, simple x → partOf y x → y = x) :
    constituent ≠ body ∧ (∃ y, partOf y body ∧ y ≠ body) ∧ ¬ simple body := by
  have distinct : constituent ≠ body := by
    intro same
    have lengths := congrArg size same
    omega
  exact ⟨distinct,⟨constituent,belongs,distinct⟩,fun h => distinct (criterion body constituent h belongs)⟩

/-- I.8. One change reduces magnitude at constant color and figure. A second changes color at constant magnitude and figure. Augustine also gives a third change of shape which the Master does not reproduce. SCTA pll1d8c3-d1e3478. -/
theorem two_changes_in_a_body_distinguish_magnitude_and_color_even_while_the_same_figure_persists {State Magnitude Colour Figure : Type}
    (before reduced original recolored : State)
    (magnitude : State → Magnitude)
    (color : State → Colour)
    (figure : State → Figure)
    (smaller : magnitude before ≠ magnitude reduced)
    (samePaint : color before = color reduced)
    (sameShape : figure before = figure reduced)
    (changedPaint : color original ≠ color recolored)
    (sameSize : magnitude original = magnitude recolored)
    (fixedShape : figure original = figure recolored) :
    ¬ (∀ x y, color x = color y ∧ figure x = figure y → magnitude x = magnitude y) ∧ ¬ (∀ x y, magnitude x = magnitude y ∧ figure x = figure y → color x = color y) := by
  have first := unchanged_figure_with_changed_color_excludes_functional_identity before reduced (fun s => (color s, figure s)) magnitude (Prod.ext samePaint sameShape) smaller
  have second := unchanged_figure_with_changed_color_excludes_functional_identity original recolored (fun s => (magnitude s, figure s)) color (Prod.ext sameSize fixedShape) changedPaint
  constructor
  · intro depends
    apply first
    intro x y h
    exact depends x y ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro depends
    apply second
    intro x y h
    exact depends x y ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

/-- I.8. Augustine distinguishes a confession of the faith from seeing how the divine things believed are. Under the original author’s further supposition of a partial seer, speaking does not confer sight upon a hearer whose heart remains unclean. SCTA pll1d8c8-d1e3534. -/
theorem a_hearer_can_believe_what_he_cannot_see_and_a_speakers_partial_sight_cannot_remove_that_condition {Mind Judgment Mode : Type}
    (hearer speaker : Mind)
    (teaching : Judgment)
    (belief insight : Mode)
    (grasps : Mind → Judgment → Mode → Prop)
    (pure : Mind → Prop)
    (speaksTo : Mind → Mind → Prop)
    (assent : grasps hearer teaching belief)
    (unclean : ¬ pure hearer)
    (condition : ∀ m, grasps m teaching insight → pure m)
    (speakerSees : grasps speaker teaching insight)
    (address : speaksTo speaker hearer) :
    belief ≠ insight ∧ ¬ grasps hearer teaching insight ∧ ¬ (∀ m, ¬ grasps m teaching insight) ∧ ¬ (∀ x y, grasps x teaching insight → speaksTo x y → grasps y teaching insight) := by
  have limited := the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode hearer teaching teaching belief insight grasps pure assent unclean condition
  have unable : ¬ grasps hearer teaching insight := fun h => unclean (limited.1 hearer h)
  exact ⟨fun h => limited.2.2 ⟨rfl,h⟩,unable,fun none => none speaker speakerSees,fun transfer => unable (transfer speaker hearer speakerSees address)⟩

/-- I.8. De Trinitate XV.17.28 applies the identity of what is had intrinsically to each divine person. The body with a color and the Father with his Son test two different possible enlargements of its scope. SCTA pll1d8c8-d1e3551. -/
theorem simplicity_of_each_of_the_three_does_not_identify_a_body_with_its_color_or_the_father_with_his_son {Being : Type}
    (father son body color : Being)
    (divine : Being → Prop)
    (hasWithin hasRelative : Being → Being → Prop)
    (fatherDivine : divine father)
    (fatherAndSon : hasRelative father son)
    (persons : father ≠ son)
    (rule : ∀ p a, divine p → hasWithin p a → p = a)
    (colored : hasWithin body color)
    (different : body ≠ color) :
    (∀ a, hasWithin father a → father = a) ∧ ¬ divine body ∧ ¬ (∀ x y, hasWithin x y → x = y) ∧ ¬ (∀ x y, hasRelative x y → x = y) := by
  have relative := personal_having_is_an_exception_to_identity_of_haver_and_had father son hasRelative fatherAndSon persons
  exact ⟨fun a h => rule father a fatherDivine h,fun h => different (rule body color h colored),fun all => different (all body color colored),relative⟩

/-- I.8. The second Hilary excerpt is VIII.43, on the seal in John 6:27. It excludes the bodily receiving of an adventitious shape. The Son has life from the Father in his birth. SCTA pll1d8c8-d1e3498. -/
theorem the_sealed_sons_possession_of_life_has_a_different_basis_from_a_body_receiving_an_impressed_figure {Bearer : Type}
    (son wax : Bearer)
    (sealed receivesShape lifeByBirth : Bearer → Prop)
    (life : Bearer → Bearer)
    (moldable : Bearer → Prop)
    (sonSealed : sealed son)
    (imprint : sealed wax ∧ receivesShape wax)
    (material : ∀ x, receivesShape x → moldable x)
    (divine : ¬ moldable son)
    (birth : lifeByBirth son)
    (intrinsic : ∀ x, lifeByBirth x → life x = x) :
    (sealed son ∧ life son = son ∧ ¬ receivesShape son) ∧ (∃ x, sealed x ∧ receivesShape x) ∧ ¬ (∀ x, sealed x → receivesShape x) := by
  have noImprint : ¬ receivesShape son := fun h => divine (material son h)
  exact ⟨⟨sonSealed,intrinsic son birth,noImprint⟩,⟨wax,imprint⟩,fun rule => noImprint (rule son sonSealed)⟩

/-- I.8. Jerome names the divine title in Exodus in his list for Marcella. The gloss adds the argument from the beginning and change in creatures and the immutable actuality of the Creator. SCTA pll1d8c1-d1e3511. -/
theorem the_sixth_divine_name_and_its_extended_gloss_have_distinct_grounds_for_comparing_creaturely_and_divine_being {Being : Type}
    (creator creature : Being)
    (actuallyIs begins mutable unqualifiedBeing : Being → Prop)
    (facts : actuallyIs creature ∧ mutable creature)
    (divine : unqualifiedBeing creator)
    (qualification : ∀ x, unqualifiedBeing x → ¬ begins x ∧ ¬ mutable x) :
    (actuallyIs creature ∧ ¬ unqualifiedBeing creature) ∧ (¬ begins creator ∧ ¬ mutable creator) ∧ creature ≠ creator := by
  have limit := fun proper => (qualification creature proper).2 facts.2
  exact ⟨⟨facts.1,limit⟩,qualification creator divine,fun eq => limit (eq ▸ divine)⟩

/-- I.8. Lombard separately explains the misleading exclusive readings of was, is and will be. Each can wrongly suggest an absence in another time. SCTA pll1d8c1-d1e3533. -/
theorem the_three_exclusive_tense_readings_each_exclude_an_occasion_that_the_unbroken_divine_existence_covers {Time : Type}
    (past present future : Time)
    (existsAt : Time → Prop)
    (always : ∀ t, existsAt t) :
    (¬ (existsAt past ∧ ¬ existsAt present) ∧ ¬ (existsAt present ∧ ¬ existsAt past) ∧ ¬ (existsAt future ∧ ¬ existsAt present)) ∧ (existsAt past ∧ existsAt present ∧ existsAt future) := by
  have actual := (eternal_existence_excludes_an_earlier_or_later_absence past present future existsAt always).1
  exact ⟨⟨fun limited => limited.2 actual.2.1,fun late => late.2 actual.1,fun stillFuture => stillFuture.2 actual.2.1⟩,actual⟩

/-- I.8. Actual stability and impossibility of change are distinct conditions. Augustine calls the second the proper immutability of the divine substance. SCTA pll1d8c2-d1e3480. -/
theorem a_creature_can_remain_actually_unchanged_while_failing_the_stronger_condition_of_immutability {Being State : Type}
    (creature god : Being)
    (actual alternative : State)
    (has : Being → State → Prop)
    (immutable : Being → Prop)
    (now : has creature actual)
    (openState : ¬ has creature alternative)
    (stable : ∀ b s t, immutable b → has b s → has b t)
    (divine : immutable god ∧ has god actual) :
    (has creature actual ∧ ¬ immutable creature) ∧ (has god alternative ∧ creature ≠ god) := by
  have mutableCreature : ¬ immutable creature := fun h => openState (stable creature actual alternative h now)
  exact ⟨⟨now,mutableCreature⟩,stable god actual alternative divine.1 divine.2,fun eq => mutableCreature (eq ▸ divine.1)⟩

/-- I.8. Augustine’s original Genesis account distinguishes a bodily creature changing by time and place, a spirit changing in time and the Creator changing by neither. SCTA pll1d8c2-d1e3569. -/
theorem created_spirit_and_body_differ_as_to_spatial_motion_even_when_both_are_capable_of_temporal_change {Being : Type}
    (creator soul body : Being)
    (movesInTime movesInPlace : Being → Prop)
    (spiritual : movesInTime soul ∧ ¬ movesInPlace soul)
    (corporeal : movesInTime body ∧ movesInPlace body)
    (divine : ¬ movesInTime creator ∧ ¬ movesInPlace creator) :
    (∃ x, movesInTime x ∧ ¬ movesInPlace x) ∧ (∃ x, movesInTime x ∧ movesInPlace x) ∧ (soul ≠ body ∧ soul ≠ creator) := by
  exact ⟨⟨soul,spiritual⟩,⟨body,corporeal⟩,fun eq => spiritual.2 (eq ▸ corporeal.2),fun eq => divine.1 (eq ▸ spiritual.1)⟩

/-- I.8. Augustine gives two directions of moral death. The sinner can cease to live justly and a person becoming just can die to sin, while the soul continues to live in both cases. SCTA pll1d8c2-d1e3593. -/
theorem dying_to_justice_and_dying_to_sin_are_opposed_changes_of_state_in_one_continuing_life {State : Type}
    (first second : State)
    (alive just sinful : State → Prop)
    (life : alive first ∧ alive second)
    (passage : just first ∧ sinful second)
    (opposition : ∀ t, sinful t → ¬ just t)
    (recovery : ∃ r, alive r ∧ just r ∧ ¬ sinful r) :
    (alive first ∧ alive second ∧ just first ∧ ¬ just second) ∧ (∃ r, alive r ∧ sinful second ∧ ¬ sinful r) := by
  obtain ⟨r,remains,_,healed⟩ := recovery
  exact ⟨⟨life.1,life.2,passage.1,opposition second passage.2⟩,⟨r,remains,passage.2,healed⟩⟩

/-- I.8. God is called great and good without the corporeal conditions of bulk and qualifying accidents. The distinct names reach one simple reality. SCTA pll1d8c4-d1e3475. -/
theorem divine_names_of_greatness_and_goodness_do_not_compose_their_referent_out_of_bodily_magnitude_and_a_quality {Name Reality : Type}
    (great good : Name)
    (denotes : Name → Reality)
    (god : Reality)
    (essential : Name → Prop)
    (byBulk byQuality : Name → Prop)
    (names : great ≠ good)
    (meaning : essential great ∧ essential good)
    (common : ∀ n, essential n → denotes n = god)
    (nonbodily : ¬ byBulk great ∧ ¬ byQuality good) :
    (great ≠ good ∧ denotes great = denotes good) ∧ (¬ byBulk great ∧ ¬ byQuality good) := by
  exact ⟨essential_names_agree_despite_plurality great good denotes god essential names meaning.1 meaning.2 common,nonbodily⟩

/-- I.8. A human mind can exist while lacking every virtue mentioned. The same predicative form therefore cannot by itself make the mind numerically identical with its justice, courage or prudence. SCTA pll1d8c5-d1e3486. -/
theorem a_rational_soul_can_subsist_without_the_virtues_whose_divine_names_refer_to_one_essence {Being Virtue : Type}
    (mind god : Being)
    (justice : Virtue)
    (existsInItself : Being → Prop)
    (hasVirtue : Being → Virtue → Prop)
    (human : existsInItself mind ∧ (∀ v, ¬ hasVirtue mind v))
    (divine : existsInItself god ∧ (∀ v, hasVirtue god v)) :
    (∃ b, existsInItself b ∧ ¬ hasVirtue b justice) ∧ mind ≠ god ∧ ¬ (∀ b, existsInItself b → hasVirtue b justice) := by
  exact ⟨⟨mind,human.1,human.2 justice⟩,fun eq => human.2 justice (eq ▸ divine.2 justice),fun universal => human.2 justice (universal mind human.1)⟩

/-- I.8. Augustine lists positive divine activities while excluding creaturely conditions of need, posture and habit or enclosure. These provide separate applications of the category restriction. SCTA pll1d8c6-d1e3477. -/
theorem creating_presiding_and_containing_do_not_require_need_posture_or_an_enveloping_garment_in_the_divine_agent {Being : Type}
    (creator : Being)
    (creates needs presides seated contains clothed : Being → Prop)
    (acts : creates creator ∧ presides creator ∧ contains creator)
    (removed : ¬ needs creator ∧ ¬ seated creator ∧ ¬ clothed creator) :
    ¬ (∀ x, creates x → needs x) ∧ ¬ (∀ x, presides x → seated x) ∧ ¬ (∀ x, contains x → clothed x) := by
  exact ⟨fun h => removed.1 (h creator acts.1),fun h => removed.2.1 (h creator acts.2.1),fun h => removed.2.2 (h creator acts.2.2)⟩

/-- I.8. Augustine pairs ubiquitous presence with absence of spatial containment, eternity with absence of temporal succession, and making change with absence of suffering. SCTA pll1d8c6-d1e3477. -/
theorem being_everywhere_and_eternal_do_not_locate_the_creator_in_a_place_or_make_him_a_temporal_recipient_of_passions {Being : Type}
    (maker work : Being)
    (everywhere contained eternal successive changes suffers : Being → Prop)
    (produces : Being → Being → Prop)
    (ground : everywhere maker ∧ eternal maker)
    (limits : ¬ contained maker ∧ ¬ successive maker ∧ ¬ suffers maker)
    (effect : produces maker work ∧ changes work) :
    (everywhere maker ∧ ¬ contained maker) ∧ (eternal maker ∧ ¬ successive maker) ∧ ¬ (∀ p q, produces p q → changes q → suffers p) := by
  exact ⟨⟨ground.1,limits.1⟩,⟨ground.2,limits.2.1⟩,fun transfer => limits.2.2 (transfer maker work effect.1 effect.2)⟩

/-- I.8. Lombard’s example of goodness excludes a goodness inhering in God like an accident. If being a subject strictly requires something distinct to inhere, goodness as identical with divine essence cannot be that accident. SCTA pll1d8c7-d1e3477. -/
theorem being_the_subject_of_a_quality_and_being_the_goodness_predicated_of_oneself_have_different_conditions {Being Feature : Type}
    (god : Being)
    (goodness : Feature)
    (referent : Feature → Being)
    (inheres : Feature → Being → Prop)
    (essential : referent goodness = god)
    (different : ∀ f x, inheres f x → referent f ≠ x) :
    ¬ inheres goodness god ∧ ¬ (∀ f x, referent f = x → inheres f x) := by
  have noAcc := fun h => different goodness god h essential
  exact ⟨noAcc,fun universal => noAcc (universal goodness god essential)⟩

/-- I.8. Calling God substance through ordinary usage and naming an underlying subject in the strict sense are different. Augustine reserves true and proper being while allowing use of the more familiar name. SCTA pll1d8c7-d1e3477. -/
theorem the_ordinary_name_substance_can_signify_the_divine_essence_without_making_it_a_subject_for_inhering_features {Being Word : Type}
    (god : Being)
    (ordinary strict : Word)
    (names : Word → Being → Prop)
    (subject : Being → Prop)
    (custom : names ordinary god)
    (technical : ∀ x, names strict x → subject x)
    (simple : ¬ subject god) :
    (names ordinary god ∧ ¬ names strict god) ∧ ordinary ≠ strict := by
  have excluded := fun h => simple (technical god h)
  exact ⟨⟨custom,excluded⟩,fun eq => excluded (eq ▸ custom)⟩

/-- I.8. Hilary contrasts the living and luminous God with composition out of things lacking life power or light. The repeated exclusions rule out a constitution from opposed features. SCTA pll1d8c8-d1e3480. -/
theorem a_whole_which_is_life_light_and_power_throughout_cannot_depend_on_the_opposed_constituents_of_a_corporeal_composite {Being : Type}
    (god : Being)
    (constituent : Being → Being → Prop)
    (living strong light : Being → Prop)
    (throughout : ∀ p, constituent p god → living p ∧ strong p ∧ light p) :
    ¬ (∃ p, constituent p god ∧ ¬ living p) ∧ ¬ (∃ p, constituent p god ∧ ¬ strong p) ∧ ¬ (∃ p, constituent p god ∧ ¬ light p) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,part,dead⟩
    exact dead (throughout p part).1
  · rintro ⟨p,part,weak⟩
    exact weak (throughout p part).2.1
  · rintro ⟨p,part,dark⟩
    exact dark (throughout p part).2.2

/-- I.8. Boethius’s claim that the truly one cannot be a subject follows his distinction between form unreceived in matter and a form said to receive an accident through its supporting matter. SCTA pll1d8c8-d1e3516. -/
theorem the_accidental_description_of_human_nature_comes_through_its_material_subject_in_boethiuss_comparison {Form Matter Feature : Type}
    (divinity humanity : Form)
    (earthly : Matter)
    (color : Feature)
    (underlies : Matter → Form → Prop)
    (supports : Matter → Feature → Prop)
    (attributed : Feature → Form → Prop)
    (exampleCase : underlies earthly humanity ∧ supports earthly color)
    (transfer : ∀ m f a, underlies m f → supports m a → attributed a f)
    (condition : ∀ a f, attributed a f → ∃ m, underlies m f)
    (pure : ∀ m, ¬ underlies m divinity) :
    attributed color humanity ∧ ¬ attributed color divinity ∧ humanity ≠ divinity := by
  have human := transfer earthly humanity color exampleCase.1 exampleCase.2
  have notGod : ¬ attributed color divinity := by
    intro hypothesis
    obtain ⟨m,subject⟩ := condition color divinity hypothesis
    exact pure m subject
  exact ⟨human,notGod,fun eq => notGod (eq ▸ human)⟩

/-- I.8. Isidore gives two descriptions of simplicity, retaining what one has and identity of the bearer with intrinsic possession. Retention of a permanent other alone would not establish the second. SCTA pll1d8c8-d1e3568. -/
theorem being_unable_to_lose_a_possession_and_being_identical_to_what_one_has_are_distinct_tests_for_simplicity {Bearer Content Time : Type}
    (holder god : Bearer)
    (kept divine : Content)
    (has : Bearer → Content → Time → Prop)
    (whatIs : Bearer → Content)
    (retained : ∀ t, has holder kept t)
    (other : whatIs holder ≠ kept)
    (identity : whatIs god = divine)
    (permanent : ∀ t, has god divine t) :
    (∃ b x, (∀ t, has b x t) ∧ whatIs b ≠ x) ∧ (whatIs god = divine ∧ (∀ t, has god divine t)) := by
  exact ⟨⟨holder,kept,retained,other⟩,identity,permanent⟩

/-- I.8. The Father has life as what he is but has his Son relatively as another person. These two forms of having prevent reading the three persons as three names of one person. SCTA pll1d8c8-d1e3583. -/
theorem a_relative_son_and_an_intrinsic_life_prevent_treating_one_divine_substance_as_three_names_for_one_person {Person Nature : Type}
    (father son : Person)
    (life nature : Person → Nature)
    (hasRelative : Person → Person → Prop)
    (intrinsic : life father = nature father)
    (personal : hasRelative father son ∧ hasRelative son father)
    (different : father ≠ son) :
    (life father = nature father ∧ hasRelative son father) ∧ ¬ (∀ p q, hasRelative p q → p = q) ∧ ¬ (∃ p, p = father ∧ p = son) := by
  refine ⟨⟨intrinsic,personal.2⟩,personal_having_is_an_exception_to_identity_of_haver_and_had father son hasRelative personal.1 different,?_⟩
  rintro ⟨p,pf,ps⟩
  exact different (pf.symm.trans ps)

/-- I.8. A fallen angel actually sinned; a steadfast angel could then have sinned and did not. This leaves room for the gift by which the confirmed angel can no longer sin. SCTA pll1d8c2-d1e3593. -/
theorem contrasting_the_fallen_and_the_faithful_angels_separates_original_possibility_of_sin_from_its_exercise {Angel Stage : Type}
    (fallen faithful : Angel)
    (creation confirmation : Stage)
    (sins canSin : Angel → Stage → Prop)
    (fall : sins fallen creation)
    (possible : ∀ a t, sins a t → canSin a t)
    (stood : ¬ sins faithful creation ∧ canSin faithful creation)
    (gift : ¬ canSin faithful confirmation) :
    (canSin fallen creation ∧ canSin faithful creation) ∧ ¬ (∀ a, canSin a creation → sins a creation) ∧ (fallen ≠ faithful ∧ creation ≠ confirmation) := by
  exact ⟨⟨possible fallen creation fall,stood.2⟩,fun h => stood.1 (h faithful stood.2),fun eq => stood.1 (eq ▸ fall),fun eq => gift (eq ▸ stood.2)⟩

/-- I.8. Augustine appeals to the different degrees and independent presence of the mind’s determinations to deny absolute simplicity. SCTA pll1d8c4-d1e3475. -/
theorem equal_remembrance_and_different_joy_show_that_affection_is_not_fixed_by_remembrance_alone {State : Type}
    (s t : State)
    (memory joy : State → Nat)
    (steady : memory s = memory t)
    (varied : joy s < joy t) :
    (¬ (∃ f : Nat → Nat, ∀ a, joy a = f (memory a))) ∧ s ≠ t := by
  constructor
  · rintro ⟨f,rep⟩
    exact (Nat.ne_of_lt varied) ((rep s).trans ((congrArg f steady).trans (rep t).symm))
  · exact fun eq => (Nat.ne_of_lt varied) (congrArg joy eq)

/-- I.8. Boethius denies numerical plurality within what is truly one because nothing intrinsic differs from what it is. SCTA pll1d8c8-d1e3516. -/
theorem if_every_intrinsic_reality_is_the_same_as_what_god_is_then_two_different_intrinsic_constituents_cannot_be_counted {Being : Type}
    (god : Being)
    (intrinsic : Being → Being → Prop)
    (one : ∀ x, intrinsic x god → x = god) :
    (∀ x y, intrinsic x god → intrinsic y god → x = y) ∧ ¬ (∃ x y, intrinsic x god ∧ intrinsic y god ∧ x ≠ y) := by
  have unique : ∀ x y, intrinsic x god → intrinsic y god → x = y := fun x y hx hy => (one x hx).trans (one y hy).symm
  exact ⟨unique,fun ⟨x,y,hx,hy,apart⟩ => apart (unique x y hx hy)⟩

/-- I.8. Augustine separates avoiding a false divine predication from attaining a complete intellectual vision of what God is. SCTA pll1d8c6-d1e3477. -/
theorem one_can_exclude_an_unworthy_predication_while_still_lacking_a_complete_understanding_of_divine_truth {Claim : Type}
    (falseImage intrinsicTruth : Claim)
    (trueOfGod canJudge : Claim → Prop)
    (correction : ¬ trueOfGod falseImage)
    (recognized : canJudge falseImage)
    (real : trueOfGod intrinsicTruth)
    (openQuestion : ¬ canJudge intrinsicTruth) :
    (∃ c, canJudge c ∧ ¬ trueOfGod c) ∧ ¬ (∀ c, trueOfGod c → canJudge c) ∧ falseImage ≠ intrinsicTruth := by
  exact ⟨⟨falseImage,recognized,correction⟩,fun complete => openQuestion (complete intrinsicTruth real),fun eq => correction (eq ▸ real)⟩

end Lombard
