import Scholasticism.Lombard.MixedWorshipAffinityAndSponsorshipArguments
import Scholasticism.Aquinas.MoralGoodWill
import Scholasticism.Aquinas.IntellectualFaculty
import Scholasticism.Aquinas.DesireAttentionAndIgnorance

namespace Aquinas.ToOpposeOrToFollowAnErroneousJudgment

/-- I–II.19.5 s.c. with Lombard IV.39 c.6, Romans 14:23. In the conscience reading of Paul a permitted act is done against the agent’s considered judgment. The sinful mode therefore does not make the object unlawful in itself. Lombard separately reports an interpretation by the end of the act. -/
theorem pauls_rule_about_eating_with_doubt_leaves_the_food_itself_permitted {Act : Type}
    (eating : Act)
    (againstConscience lacksRightEnd defective unlawful judgedWrong : Act → Prop)
    (doubt : judgedWrong eating)
    (deliberate : ∀ a, judgedWrong a → againstConscience a)
    (conscienceRule : ∀ a, againstConscience a → defective a)
    (endRule : ∀ a, lacksRightEnd a → defective a)
    (food : ¬ unlawful eating) :
    judgedWrong eating ∧ defective eating ∧ ¬ (∀ a, defective a → unlawful a) := by
  have conscience := deliberate _ doubt
  have reading := Lombard.either_reading_of_romans_can_separate_an_acts_object_from_the_defect_ascribed_to_its_agents_conscience_or_end eating againstConscience lacksRightEnd defective unlawful (Or.inl conscience) conscienceRule endRule food
  exact ⟨doubt,reading⟩

/-- I–II.19.5 s.c. and co., with I.79.13. A conscience is an act applying a judgment to an individual deed. When the agent chooses against that application it supplies the judgment against which this act of will is measured. -/
theorem opposing_conscience_opposes_a_particular_application_of_what_the_agent_takes_as_known {Deed Item : Type}
    (conscience : Item)
    (deed : Deed)
    (applies : Item → Deed → Prop)
    (exercise faculty : Item → Prop)
    (opposes : Deed → Item → Prop)
    (particular : applies conscience deed)
    (application : ∀ x d, applies x d → exercise x)
    (distinct : ∀ x, exercise x → ¬ faculty x)
    (choice : opposes deed conscience) :
    (exercise conscience ∧ ¬ faculty conscience) ∧ (∃ x, applies x deed ∧ opposes deed x) := by
  have structureOfConscience := Aquinas.Prima.conscience_applies_knowledge_to_an_individual_deed Item Deed conscience deed applies exercise faculty particular application distinct
  exact ⟨structureOfConscience,⟨conscience,particular,choice⟩⟩

/-- I–II.19.5 arg. 3, co. and ad 3. Aquinas instantiates the principle with abstinence and with faith in Christ. A choice of an independently good object presented as forbidden can be disordered in the chosen aspect. The object cannot be classified as indifferent merely from that defect. -/
theorem a_good_object_taken_under_the_aspect_of_evil_defeats_the_restriction_to_indifferent_objects {Action Person : Type}
    (agent : Person)
    (act : Action)
    (appearsEvil wills badWilling : Person → Action → Prop)
    (intrinsicGood neutral : Action → Prop)
    (goodInItself : intrinsicGood act)
    (mistake : appearsEvil agent act)
    (chooses : wills agent act)
    (criterion : ∀ p a, wills p a → appearsEvil p a → badWilling p a)
    (separate : ∀ a, intrinsicGood a → ¬ neutral a) :
    badWilling agent act ∧ ¬ neutral act ∧ ¬ (∀ p a, badWilling p a → neutral a) := by
  have h := Aquinas.MoralGoodWill.acting_against_erring_conscience appearsEvil wills badWilling intrinsicGood agent act ⟨goodInItself,mistake⟩ chooses criterion
  have specific := separate _ h.1
  exact ⟨h.2,specific,fun restriction => specific (restriction _ _ h.2)⟩

/-- I–II.19.5 arg. 1, arg. 2 and replies. Augustine’s comparison presupposes knowledge of competing authorities. When the agent takes a lower official’s command for the sovereign’s, knowingly rejecting what the sovereign is believed to command is compatible with a false attribution of its source. -/
theorem a_precept_presented_as_the_sovereigns_command_can_be_false_in_its_attribution {Precept : Type}
    (order : Precept)
    (actuallyHigher believedHigher deliberatelyRejects rejectsAsHigher : Precept → Prop)
    (mistaken : believedHigher order)
    (lower : ¬ actuallyHigher order)
    (refusal : deliberatelyRejects order)
    (meaning : ∀ x, believedHigher x → deliberatelyRejects x → rejectsAsHigher x) :
    rejectsAsHigher order ∧ ¬ actuallyHigher order ∧ ¬ (∀ x, believedHigher x → actuallyHigher x) := by
  exact ⟨meaning _ mistaken refusal,lower,fun rule => lower (rule _ mistaken)⟩

/-- I–II.19.5 arg. 3 and ad 3. The agent can believe a course would contravene a divine command or give scandal. The reason for deeming it wrong provides a classification of the will that chooses it, even when the objective course is licit. -/
theorem a_mistaken_judgment_can_specify_the_defect_by_the_ground_it_ascribes_to_a_choice {Ground Volition : Type}
    (choiceAct : Volition)
    (allegedGround : Ground)
    (takesToBeWrongFor willDefectiveAs : Volition → Ground → Prop)
    (chosen : Volition → Prop)
    (ground : takesToBeWrongFor choiceAct allegedGround)
    (assent : chosen choiceAct)
    (attribution : ∀ a g, takesToBeWrongFor a g → chosen a → willDefectiveAs a g) :
    ∃ g, takesToBeWrongFor choiceAct g ∧ willDefectiveAs choiceAct g := by
  exact ⟨allegedGround,ground,attribution _ _ ground assent⟩

/-- I–II.19.6 s.c. John 16:2 describes persons who will regard persecution as a service to God. Aquinas supplies the moral judgment on their willing. The reported belief gives a counterexample to a sufficiency claim about conformity to the agent’s judgment. -/
theorem in_johns_prediction_a_person_can_believe_a_wrongful_deed_is_divine_service {Person : Type}
    (persecutor : Person)
    (believesServes choosesAccordingly goodWill : Person → Prop)
    (expectation : believesServes persecutor)
    (conformity : choosesAccordingly persecutor)
    (moralPremise : ¬ goodWill persecutor) :
    (believesServes persecutor ∧ choosesAccordingly persecutor) ∧ ¬ (∀ p, choosesAccordingly p → goodWill p) := by
  exact ⟨⟨expectation,conformity⟩,fun rule => moralPremise (rule _ conformity)⟩

/-- I–II.19.6 arg. 1 and ad 1. Dionysius’s principle of full goodness imposes both suitability of the object and suitability in apprehension. One defect suffices to defeat goodness. Aquinas subsequently qualifies culpability by the cause of the ignorance. -/
theorem the_two_conditions_of_good_willing_make_conformity_alone_insufficient {Act : Type}
    (sincereError : Act)
    (rightInItself rightAsPresented goodInBoth : Act → Prop)
    (conformity : rightAsPresented sincereError)
    (defect : ¬ rightInItself sincereError)
    (integrity : ∀ a, goodInBoth a ↔ rightInItself a ∧ rightAsPresented a) :
    ¬ goodInBoth sincereError ∧ ¬ (∀ a, rightAsPresented a → goodInBoth a) := by
  have lacking : ¬ goodInBoth sincereError := fun h => defect ((integrity _).1 h).1
  exact ⟨lacking,fun rule => lacking (rule _ conformity)⟩

/-- I–II.19.6 co. Direct choice to remain ignorant or culpable failure to learn a known duty differs from nonnegligent error as to the identity of one’s spouse. The same observed agreement with a mistaken judgment is consistent with different verdicts about excuse. -/
theorem a_culpably_unlearned_rule_and_an_unavoidable_mistake_about_a_person_need_different_judgments {Case : Type}
    (negligent innocent : Case)
    (duty able learns imputable excused follows involuntary : Case → Prop)
    (owed : duty negligent)
    (canLearn : able negligent)
    (omitted : ¬ learns negligent)
    (omissions : ∀ c, duty c → able c → ¬ learns c → imputable c)
    (blame : ∀ c, imputable c → ¬ excused c)
    (identityError : involuntary innocent)
    (nonvoluntary : ∀ c, involuntary c → excused c)
    (followsBoth : follows negligent ∧ follows innocent) :
    (imputable negligent ∧ ¬ excused negligent) ∧ excused innocent ∧ ¬ (∀ c, follows c → excused c) := by
  have fault := Aquinas.DesireAttentionAndIgnorance.ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn negligent duty able learns imputable excused owed canLearn omitted omissions blame
  have verdict := Aquinas.MoralGoodWill.culpable_and_inculpable_error involuntary excused imputable imputable innocent negligent identityError nonvoluntary fault.1 (fun _ h => h) blame
  exact ⟨fault,verdict.1,fun rule => fault.2 (rule _ followsBoth.1)⟩

/-- I–II.19.6 arg. 2 and ad 2. An infallible rule can be presented in a fallible human judgment. Truth of the rule supplies no unrestricted guarantee that the judgment corresponds to it. -/
theorem conformity_to_a_fallible_presentation_does_not_entail_conformity_to_the_rule_presented :
    ∃ (command judged commandedChoice : Bool → Prop),
      (∀ a, commandedChoice a ↔ judged a) ∧ (∃ a, commandedChoice a ∧ ¬ command a) ∧
      (∃ a, command a ∧ ¬ judged a) := by
  exact ⟨(· = true),(· = false),(· = false),fun _ => Iff.rfl,
    ⟨false,rfl,by decide⟩,⟨true,rfl,by decide⟩⟩

/-- I–II.19.6 arg. 3 and ad 3. Two branches under a retained culpable error can each be bad. Aquinas treats abandoning the avoidable error as a third feasible course. The same structure occurs in his example of retaining or abandoning an intention of vainglory. -/
inductive ResponseToError where
  | obeyWithoutCorrection | defyWithoutCorrection | correctTheError
  deriving DecidableEq

theorem two_faulty_branches_under_a_retained_error_do_not_exhaust_the_available_courses :
    ∃ (retains bad feasible : ResponseToError → Prop),
      (∀ r, retains r → bad r) ∧ retains .obeyWithoutCorrection ∧ retains .defyWithoutCorrection ∧
      (∀ r, feasible r) ∧ (∃ r, feasible r ∧ ¬ retains r ∧ ¬ bad r) := by
  let retained := fun r : ResponseToError => r ≠ .correctTheError
  exact ⟨retained,retained,fun _ => True,fun _ h => h,by decide,by decide,fun _ => trivial,
    ⟨.correctTheError,trivial,fun h => h rfl,fun h => h rfl⟩⟩

end Aquinas.ToOpposeOrToFollowAnErroneousJudgment
