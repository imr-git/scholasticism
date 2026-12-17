import Scholasticism.Lombard.EndsOfLoveArguments
import Scholasticism.Aquinas.MoralUse

namespace Aquinas.UsingAnEndAndExecutingAChoice

/-- I–II.16.3 arg. 1–2, s.c. and ad 1–2. Whatever is enjoyed falls within broad use as taking something into the power of the will. An instrument that is taken while appetite does not rest illustrates that the converse fails. Neither broad use nor delight in the ultimate object refers that object to something beyond it. -/
theorem augustines_broad_use_of_an_end_and_strict_application_as_a_means_diverge {Good : Type}
    (instrument last : Good)
    (taken rests enjoys : Good → Prop)
    (applied subordinate : Good → Good → Prop)
    (atHand : taken instrument)
    (further : ¬ rests instrument)
    (analysis : ∀ x, enjoys x → taken x ∧ rests x)
    (joy : enjoys last)
    (application : ∀ x y, applied x y → subordinate x y)
    (finality : ∀ y, ¬ subordinate last y) :
    (taken last ∧ ¬ (∃ y, applied last y)) ∧ (∃ x, taken x ∧ ¬ enjoys x) := by
  have readings := Lombard.broad_use_includes_but_exceeds_enjoyment instrument taken rests enjoys atHand further analysis
  have noUse := Aquinas.MoralUse.an_absolute_end_cannot_be_used_as_a_means applied subordinate last application finality
  exact ⟨⟨readings.1 _ joy,noUse⟩,readings.2⟩

/-- I–II.16.3 co. Aquinas says the miser desires money as his object and his own possession of it as the attainment. The value of possessing it depends upon the money’s value; the search for it is directed to having it. These opposite explanatory directions are relations of different kinds. -/
theorem money_and_having_it_can_explain_one_another_in_different_respects {Good : Type}
    (money possession : Good)
    (valuableThrough soughtFor : Good → Good → Prop)
    (worth : valuableThrough possession money)
    (pursuit : soughtFor money possession)
    (asymmetry : ∀ x y, valuableThrough x y → ¬ valuableThrough y x) :
    (valuableThrough possession money ∧ soughtFor money possession) ∧ ¬ (∀ x y, soughtFor x y → valuableThrough x y) := by
  exact ⟨⟨worth,pursuit⟩,fun collapse => asymmetry _ _ worth (collapse _ _ pursuit)⟩

/-- I–II.16.3 arg. 3 and ad 3. The objector reads Hilary’s use in the Gift as instrumental use of the Spirit. Augustine explains the term as love, delight and blessedness. On this reading the Holy Spirit as ultimate end can truly be named in the formula while remaining outside strict subordination. -/
theorem use_in_the_gift_can_name_rest_and_love_without_instrumentalizing_the_spirit {Good : Type}
    (spirit : Good)
    (divine rests broad : Good → Prop)
    (strictUse subordinate : Good → Good → Prop)
    (gift : divine spirit ∧ rests spirit)
    (gloss : ∀ x, rests x → broad x)
    (endRule : ∀ x y, divine x → ¬ subordinate x y)
    (useRule : ∀ x y, strictUse x y → subordinate x y) :
    (broad spirit ∧ ¬ (∃ y, strictUse spirit y)) ∧ ¬ (∀ x, broad x → ∃ y, strictUse x y) := by
  have wide := gloss _ gift.2
  have no : ¬ (∃ y, strictUse spirit y) := by
    rintro ⟨y,h⟩
    exact endRule _ _ gift.1 (useRule _ _ h)
  exact ⟨⟨wide,no⟩,fun all => no (all _ wide)⟩

/-- I–II.16.4 arg. 1, s.c., co. and ad 1. Choice completes the will’s disposition toward a means. Its realization in the thing still requires an application and then execution. Damascene orders executive use after choice. Use of reason to compare the means occurs before choice. -/
theorem considering_a_means_and_applying_an_executive_power_bracket_its_choice {Act : Type}
    (deliberation choice activation execution : Act)
    (prior : Act → Act → Prop)
    (reasoning : prior deliberation choice)
    (move : prior choice activation)
    (performance : prior activation execution)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x)
    (chain : ∀ x y z, prior x y → prior y z → prior x z) :
    (prior choice execution ∧ prior activation execution) ∧ (prior deliberation choice ∧ deliberation ≠ activation) := by
  have h := Aquinas.MoralUse.executive_use_follows_choice prior deliberation choice activation reasoning move asymmetry
  exact ⟨⟨chain _ _ _ move performance,performance⟩,h.1,h.2.2⟩

/-- I–II.16.4 arg. 2 and ad 2. The objector counts preference over alternatives as a second relation in choice. A prior cause can have more relations to its effects than a subsequent cause. The number of attributed relations is therefore no criterion for the order of these acts. -/
theorem the_number_of_relations_attributed_to_an_act_does_not_fix_its_priority {Cause : Type}
    (first second : Cause)
    (count : Cause → Nat)
    (prior : Cause → Cause → Prop)
    (sourceFirst : prior first second)
    (effects : count second < count first)
    (ordered : ∀ x y, prior x y → ¬ prior y x) :
    ¬ (∀ x y, count x < count y → prior x y) := by
  exact fun rule => ordered _ _ sourceFirst (rule _ _ effects)

/-- I–II.16.4 arg. 3 and ad 3. The will can apply itself to consenting or choosing. A rule placing choice before executive use when the object is held fixed does not place every choice before any use whatever. Self-application to a prior act supplies the cross-object comparison. -/
theorem use_of_reason_for_an_earlier_act_can_precede_the_choice_of_another_object {Event Object : Type}
    (earlierAct laterAct : Object)
    (choice use : Object → Event)
    (before : Event → Event → Prop)
    (same : ∀ x, before (choice x) (use x))
    (usesToPrepare : before (use earlierAct) (choice laterAct))
    (strict : ∀ e f, before e f → ¬ before f e) :
    (earlierAct ≠ laterAct ∧ before (choice laterAct) (use laterAct)) ∧ ¬ (∀ x y, before (choice x) (use y)) := by
  have reversed := strict _ _ usesToPrepare
  have different : earlierAct ≠ laterAct := by
    intro eq
    subst laterAct
    exact reversed (same _)
  exact ⟨⟨different,same _⟩,fun all => reversed (all _ _)⟩

end Aquinas.UsingAnEndAndExecutingAChoice
