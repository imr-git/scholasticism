import Scholasticism.Aquinas.HumanOrigins

namespace Aquinas.Prima

/-- ST I.93.1. Likeness, exemplar, and a perfect image. -/
theorem derivative_likeness_can_be_an_imperfect_image
    (E : Type)
    (human god : E)
    (resembles fromExemplar image perfect equalInPerfection : E → E → Prop)
    (likeness : resembles human god)
    (origin : fromExemplar human god)
    (definition : ∀ x y, resembles x y → fromExemplar x y → image x y)
    (equality : ∀ x y, perfect x y → equalInPerfection x y)
    (disparity : ¬ equalInPerfection human god)
    : image human god ∧ ¬ perfect human god := ⟨definition human god likeness origin, fun h => disparity (equality human god h)⟩

/-- ST I.93.2. The likeness proper to an image. -/
theorem being_and_life_alone_do_not_constitute_the_divine_image
    (E : Type)
    (plant : E)
    (lives intellectual image : E → Prop)
    (vegetative : lives plant)
    (limited : ¬ intellectual plant)
    (specific : ∀ x, image x → intellectual x)
    : lives plant ∧ ¬ image plant := ⟨vegetative, fun h => limited (specific plant h)⟩

/-- ST I.93.3. Angels, human beings and the principal criterion. -/
theorem the_principal_and_secondary_rankings_of_images_can_differ
    (E : Type)
    (angel human : E)
    (intellectualRank secondaryAnalogy closerAsImage : E → E → Prop)
    (primary : intellectualRank angel human)
    (secondary : secondaryAnalogy human angel)
    (measure : ∀ x y, intellectualRank x y → closerAsImage x y)
    : closerAsImage angel human ∧ secondaryAnalogy human angel := ⟨measure angel human primary, secondary⟩

/-- ST I.93.4. Three levels of the image. -/
theorem the_natural_image_is_universal_while_glory_is_a_further_perfection
    (E : Type)
    (human capableOfGod naturalImage perfectLove gloriousImage : E → Prop)
    (mind : ∀ x, human x → capableOfGod x)
    (creation : ∀ x, capableOfGod x → naturalImage x)
    (consummation : ∀ x, gloriousImage x → perfectLove x)
    (pilgrim : ∃ x, human x ∧ ¬ perfectLove x)
    : (∀ x, human x → naturalImage x) ∧ ¬ (∀ x, human x → gloriousImage x) := ⟨fun x h => creation x (mind x h), fun h => pilgrim.elim (fun x ⟨person, limit⟩ => limit (consummation x (h x person)))⟩

/-- ST I.93.5. The one nature and the three persons. -/
theorem a_likeness_of_intellectual_nature_can_represent_procession
    (E : Type)
    (mind : E)
    (imitatesNature wordAndLove representsPersons : E → Prop)
    (likeness : imitatesNature mind)
    (operations : ∀ x, imitatesNature x → wordAndLove x)
    (exemplar : ∀ x, wordAndLove x → representsPersons x)
    : imitatesNature mind ∧ representsPersons mind := ⟨likeness, exemplar mind (operations mind likeness)⟩

/-- ST I.93.6. Image in the mind and vestige in the other parts. -/
theorem a_trace_of_divine_art_can_fall_short_of_the_image
    (E : Type)
    (body mind : E)
    (ordered signOfArt image intellectual : E → Prop)
    (order : ordered body)
    (traceRule : ∀ x, ordered x → signOfArt x)
    (limit : ¬ intellectual body)
    (proper : ∀ x, image x → intellectual x)
    (mental : image mind)
    : signOfArt body ∧ ¬ image body ∧ image mind := ⟨traceRule body order, fun h => limit (proper body h), mental⟩

/-- ST I.93.7. The image principally in actual operations. -/
theorem the_order_from_knowledge_to_word_and_love_is_manifest_in_act
    (E : Type)
    (knowledge word love : E)
    (proceedsFrom dependentOn : E → E → Prop)
    (speech : proceedsFrom word knowledge)
    (affection : proceedsFrom love word)
    (origin : ∀ x y, proceedsFrom x y → dependentOn x y)
    (transitive : ∀ x y z, dependentOn x y → dependentOn y z → dependentOn x z)
    : dependentOn love knowledge := transitive love word knowledge (origin love word affection) (origin word knowledge speech)

/-- ST I.93.8. Reference of the image to God as object. -/
theorem self_knowledge_can_reach_the_exemplar_indirectly
    (E : Type)
    (mind god : E)
    (imageOf beholds reachesIndirectly : E → E → Prop)
    (selfAttention : beholds mind mind)
    (exemplar : imageOf mind god)
    (mirror : ∀ x y z, beholds x y → imageOf y z → reachesIndirectly x z)
    : reachesIndirectly mind god := mirror mind mind god selfAttention exemplar

/-- ST I.93.9. Two senses of likeness. -/
theorem likeness_can_be_more_extensive_than_image
    (E : Type)
    (creature : E)
    (like image commonPerfection copiesSpecies : E → Prop)
    (shared : commonPerfection creature)
    (broad : ∀ x, commonPerfection x → like x)
    (proper : ∀ x, image x → copiesSpecies x)
    (lesser : ¬ copiesSpecies creature)
    : like creature ∧ ¬ image creature := ⟨broad creature shared, fun h => lesser (proper creature h)⟩

/-- ST I.94.1. Knowledge of God in the first human state. -/
theorem the_original_possibility_of_falling_excludes_ordinary_beatific_vision
    (E : Type)
    (adam : E)
    (seesEssence cannotTurn falls : E → Prop)
    (vision : ∀ x, seesEssence x → cannotTurn x)
    (steadfast : ∀ x, cannotTurn x → ¬ falls x)
    (fall : falls adam)
    : ¬ seesEssence adam := fun h => steadfast adam (vision adam h) fall

/-- ST I.94.2. Adam’s knowledge of angels. -/
theorem knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence
    (E : Type)
    (adam : E)
    (perfectsAngelKnowledge sufficientLikeness naturalEmbodied : E → Prop)
    (state : naturalEmbodied adam)
    (limitation : ∀ x, naturalEmbodied x → ¬ sufficientLikeness x)
    (route : ∀ x, perfectsAngelKnowledge x → sufficientLikeness x)
    : ¬ perfectsAngelKnowledge adam := fun h => limitation adam state (route adam h)

/-- ST I.94.3. The first teacher’s knowledge. -/
theorem knowledge_needed_for_governance_does_not_extend_to_arbitrary_particulars
    (E : Type)
    (practicalTeaching stones : E)
    (necessaryForOffice possessed naturallyDiscoverable : E → Prop)
    (role : necessaryForOffice practicalTeaching)
    (initialGift : ∀ f, necessaryForOffice f → possessed f)
    (limit : ∀ f, possessed f → necessaryForOffice f ∨ naturallyDiscoverable f)
    (count : ¬ necessaryForOffice stones ∧ ¬ naturallyDiscoverable stones)
    : possessed practicalTeaching ∧ ¬ possessed stones := ⟨initialGift practicalTeaching role, fun h => (limit stones h).elim count.1 count.2⟩

/-- ST I.94.4. Rectitude and deception. -/
theorem original_rectitude_excludes_error_from_a_disordered_lower_power
    (E : Type)
    (adam : E)
    (deceived lowerInterference rectitude : E → Prop)
    (original : rectitude adam)
    (source : ∀ x, deceived x → lowerInterference x)
    (ordering : ∀ x, rectitude x → ¬ lowerInterference x)
    : ¬ deceived adam := fun h => ordering adam original (source adam h)

/-- ST I.95.1. Grace in the state of original justice. -/
theorem original_subordination_requires_a_supernatural_gift
    (E : Type)
    (adam : E)
    (completeOrder naturallySufficient grace : E → Prop)
    (integrity : completeOrder adam)
    (exceeds : ¬ naturallySufficient adam)
    (cause : ∀ x, completeOrder x → naturallySufficient x ∨ grace x)
    : grace adam := (cause adam integrity).resolve_left exceeds

/-- ST I.95.2. The passions of innocence. -/
theorem innocence_allows_joy_and_excludes_distress
    (E : Type)
    (state : E)
    (presentGood presentEvil joy distress : E → Prop)
    (good : presentGood state)
    (noEvil : ¬ presentEvil state)
    (affection : ∀ s, presentGood s → joy s)
    (sorrow : ∀ s, distress s → presentEvil s)
    : joy state ∧ ¬ distress state := ⟨affection state good, fun h => noEvil (sorrow state h)⟩

/-- ST I.95.3. Habit and exercise under original justice. -/
theorem a_conditional_virtue_can_be_present_without_its_exercise
    (E : Type)
    (virtuous : E)
    (disposedToRepent hasSinned repents : E → Prop)
    (habit : disposedToRepent virtuous)
    (innocence : ¬ hasSinned virtuous)
    (occasion : ∀ x, repents x → hasSinned x)
    : disposedToRepent virtuous ∧ ¬ repents virtuous := ⟨habit, fun h => innocence (occasion virtuous h)⟩

/-- ST I.95.4. Measures of merit. -/
theorem merit_can_be_compared_by_grace_and_by_relative_difficulty
    (E : Type)
    (innocent fallen : E)
    (moreGrace greaterDifficulty higherByGrace higherByEffort : E → E → Prop)
    (original : moreGrace innocent fallen)
    (difficulty : greaterDifficulty fallen innocent)
    (root : ∀ x y, moreGrace x y → higherByGrace x y)
    (proportion : ∀ x y, greaterDifficulty x y → higherByEffort x y)
    : higherByGrace innocent fallen ∧ higherByEffort fallen innocent := ⟨root innocent fallen original, proportion fallen innocent difficulty⟩

end Aquinas.Prima
