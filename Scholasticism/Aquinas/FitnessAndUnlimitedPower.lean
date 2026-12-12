import Scholasticism.Aquinas.AssumableNature
import Scholasticism.Aquinas.ImageAndInnocence
import Scholasticism.Aquinas.WhyTheWordRestores

namespace Aquinas.FitnessAndUnlimitedPower

/-- III.4.1 arg. 1 and co. Grant to the objector the full range of divine power. The creature-side conjunction used by Aquinas singles out human nature in a different respect. -/
theorem the_full_range_of_divine_power_is_compatible_with_one_kind_meeting_both_grounds_of_fitness
    (reaches needsRepair withinPower : Aquinas.AssumableNature.CreatedKind → Prop)
    (image : reaches .human) (wound : needsRepair .human)
    (traceOnly : ¬ reaches .irrational) (noRemedialNeed : ¬ needsRepair .angelic)
    (power : ∀ k, withinPower k) :
    (∀ k, reaches k ∧ needsRepair k ↔ k = .human) ∧
      ∃ k, withinPower k ∧ ¬ (reaches k ∧ needsRepair k) := by
  have test := Aquinas.AssumableNature.only_human_nature_meets_both_conditions reaches needsRepair image wound traceOnly noRemedialNeed
  exact ⟨test, ⟨.irrational, power _, fun both => traceOnly both.1⟩⟩

/-- III.4.1 arg. 1 and ad 1. The denomination incurable is relative to the proper causes of the subject. A higher cause able to heal is a counterexample to taking it for an absolute impossibility. -/
theorem incurable_by_the_subjects_own_principles_can_be_true_even_when_a_higher_cause_can_heal {Cause Condition : Type}
    (illness : Condition)
    (higher : Cause)
    (proper : Cause → Condition → Prop)
    (canHeal : Cause → Condition → Prop)
    (incurable : ∀ c, proper c illness → ¬ canHeal c illness)
    (divinePower : canHeal higher illness) :
    ¬ proper higher illness ∧ ¬ (∃ c, proper c illness ∧ canHeal c illness) ∧ (∃ c, canHeal c illness) := by
  exact ⟨fun own => incurable _ own divinePower, fun ⟨c, own, cure⟩ => incurable c own cure, ⟨_, divinePower⟩⟩

/-- III.4.1 arg. 2 and ad 2 with I.93.6. The mark of the maker in an irrational work does not supply the intellectual operation needed to ground the proposed higher union. -/
theorem a_trace_of_the_creator_supplies_no_operation_of_knowing_and_loving_the_word {Creature : Type}
    (body mind : Creature)
    (ordered signOfArt image intellectual reaches fitsPersonal : Creature → Prop)
    (order : ordered body)
    (traceRule : ∀ x, ordered x → signOfArt x)
    (limited : ¬ intellectual body)
    (proper : ∀ x, image x → intellectual x)
    (mental : image mind)
    (operation : ∀ x, reaches x → intellectual x)
    (higher : ∀ x, fitsPersonal x → reaches x) :
    (signOfArt body ∧ ¬ image body ∧ image mind) ∧ ¬ reaches body ∧ ¬ fitsPersonal body := by
  have contrast := Aquinas.Prima.a_trace_of_divine_art_can_fall_short_of_the_image Creature body mind ordered signOfArt image intellectual order traceRule limited proper mental
  have unavailable := fun h => limited (operation _ h)
  exact ⟨contrast, unavailable, fun h => unavailable (higher _ h)⟩

/-- III.4.1 arg. 3 and ad 3. Grant the intellectual dignity appealed to in Gregory and the existence of angelic fault. The fixed choice excludes the proposed healing and blocks the inferential move from fault to reparability. -/
theorem a_higher_intellectual_likeness_in_a_fallen_angel_does_not_supply_the_missing_reparability {Creature Time : Type}
    (angel human : Creature)
    (first later : Time)
    (bad healed : Creature → Time → Prop)
    (subsequent : Time → Time → Prop)
    (closerInImage : Creature → Creature → Prop)
    (dignity : closerInImage angel human)
    (choice : bad angel first)
    (time : subsequent first later)
    (fixed : ∀ x t u, bad x t → subsequent t u → bad x u)
    (remedy : ∀ x t, healed x t → ¬ bad x t) :
    closerInImage angel human ∧ ¬ healed angel later ∧ ¬ (∀ x, bad x first → healed x later) := by
  have noCure := Aquinas.AssumableNature.the_angelic_objection_depends_on_the_fixed_end Creature Time angel first later bad healed subsequent choice time fixed remedy
  exact ⟨dignity, noCure, fun allFault => noCure (allFault _ choice)⟩

/-- III.4.1 ad 3. A possible fresh creation supplies a counterexample to the claim that every assumption of an angelic nature would have to destroy a preexisting personal subject. Aquinas treats the lack of a reparable wound as a further question. -/
theorem creating_an_angelic_nature_in_union_from_its_beginning_removes_the_proposed_destruction {Case : Type}
    (canBeCreatedInUnion previouslyPersonal destroysPrior : Case → Prop)
    (fresh : ∃ c, canBeCreatedInUnion c ∧ ¬ previouslyPersonal c)
    (destruction : ∀ c, destroysPrior c → previouslyPersonal c) :
    (∃ c, canBeCreatedInUnion c ∧ ¬ destroysPrior c) ∧ ¬ (∀ c, canBeCreatedInUnion c → destroysPrior c) := by
  obtain ⟨c, union, freshCase⟩ := fresh
  have preserved := fun loss => freshCase (destruction c loss)
  exact ⟨⟨c, union, preserved⟩, fun claim => preserved (claim c union)⟩

/-- III.4.1 arg. 4 and ad 4. Grant that the ordered whole is more perfect than an individual part. Counting it as one by order does not make it one subsistent subject, and fitness fails for some constituents. -/
theorem a_universe_unified_by_order_need_not_be_one_person_who_can_assume_or_be_assumed {Part Whole : Type}
    (world human : Whole)
    (irrationalPart : Part)
    (morePerfect : Whole → Whole → Prop)
    (oneByOrder oneSupposit fitsAsWhole : Whole → Prop)
    (partOf : Part → Whole → Prop)
    (fitPart : Part → Prop)
    (rank : morePerfect world human)
    (system : oneByOrder world)
    (plural : ¬ oneSupposit world)
    (constituent : partOf irrationalPart world)
    (lack : ¬ fitPart irrationalPart)
    (inclusive : ∀ w, fitsAsWhole w → ∀ a, partOf a w → fitPart a) :
    (morePerfect world human ∧ oneByOrder world ∧ ¬ oneSupposit world) ∧ ¬ fitsAsWhole world ∧ ¬ (∀ w, morePerfect w human → fitsAsWhole w) := by
  have excluded := fun claim => lack (inclusive _ claim _ constituent)
  exact ⟨⟨rank, system, plural⟩, excluded, fun claim => excluded (claim _ rank)⟩

/-- III.4.1 s.c., Proverbs 8:31. The argument needs both the biblical saying and the identification of speaking Wisdom with the begotten Son. The conclusion is a fittingness claim. -/
theorem wisdoms_delight_among_human_beings_supplies_a_congruity_under_the_christological_reading {Kind Person : Type}
    (speaker son : Person)
    (human : Kind)
    (delights fitting : Person → Kind → Prop)
    (voice : speaker = son)
    (saying : delights speaker human)
    (congruity : ∀ p k, delights p k → fitting p k) :
    delights son human ∧ fitting son human := by
  subst speaker
  exact ⟨saying, congruity _ _ saying⟩

/-- III.4.1 co. A passive natural capacity extends only to effects within the order of nature. Personal union exceeds that order even for the nature selected on grounds of congruity. -/
theorem a_natures_aptitude_for_union_does_not_put_personal_union_within_its_natural_power {Effect Kind : Type}
    (human : Kind)
    (union : Effect)
    (naturallyReceives fitting : Kind → Effect → Prop)
    (withinNature : Effect → Prop)
    (limit : ∀ k e, naturallyReceives k e → withinNature e)
    (above : ¬ withinNature union)
    (congruent : fitting human union) :
    fitting human union ∧ ¬ naturallyReceives human union ∧ ¬ (∀ k e, fitting k e → naturallyReceives k e) := by
  have higher : ¬ naturallyReceives human union := fun natural => above (limit human union natural)
  exact ⟨congruent, higher, fun rule => higher (rule _ _ congruent)⟩

/-- III.4.1 arg. 2 with the express reference to III.3.8. Even the participated wisdom of a rational learner must be distinguished from personal union. The inference from likeness to actual personal union already fails here. A comparative claim about fitness needs a further premise. -/
theorem a_likeness_obtained_by_learning_cannot_make_every_likeness_a_personal_union {Person Word : Type}
    (learner : Person)
    (word : Word)
    (receives participates personallyUnited resembles : Person → Word → Prop)
    (growsInWisdom : Person → Prop)
    (lesson : receives learner word)
    (participation : ∀ x w, receives x w → participates x w)
    (instruction : ∀ x, participates x word → growsInWisdom x)
    (ordinaryLearner : ¬ personallyUnited learner word)
    (likeness : ∀ x w, participates x w → resembles x w) :
    growsInWisdom learner ∧ (∃ x, resembles x word ∧ ¬ personallyUnited x word) ∧ ¬ (∀ x, resembles x word → personallyUnited x word) := by
  have lessonCase := Aquinas.WhyTheWordRestores.participation_in_the_teachers_word_does_not_by_itself_establish_personal_union learner word receives participates personallyUnited growsInWisdom lesson participation instruction ordinaryLearner
  have resemblance := likeness _ _ (participation _ _ lesson)
  exact ⟨lessonCase.1, ⟨_, resemblance, ordinaryLearner⟩, fun allLikeness => ordinaryLearner (allLikeness _ resemblance)⟩

end Aquinas.FitnessAndUnlimitedPower
