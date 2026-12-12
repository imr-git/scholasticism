import Scholasticism.Aquinas.OneAngelicDayAndTheOrderOfTheThingsKnown
import Scholasticism.Lombard.CreationAndImage

namespace Aquinas.Prima

/-- ST I. 74.3, arg. 1 Whether every creative act requires the same wording. -/
theorem johns_universal_making_through_the_word_requires_an_explicit_fiat_for_heaven_only_if_every_such_making_must_use_that_formula
    (Kind : Type)
    (heaven light : Kind)
    (made throughWord explicitFiat : Kind → Prop)
    (works : made heaven ∧ made light)
    (mediation : ∀ x, made x → throughWord x)
    (wording : ¬ explicitFiat heaven ∧ explicitFiat light)
    : (throughWord heaven ∧ throughWord light) ∧ ¬ (∀ x, throughWord x → explicitFiat x) := by
  exact ⟨⟨mediation _ works.1,mediation _ works.2⟩,fun all => wording.1 (all _ (mediation _ works.1))⟩

/-- ST I. 74.3, arg. 2 An unlisted creature. -/
theorem water_exposes_a_gap_only_under_the_demand_that_every_creature_be_named_separately_in_the_first_creation_sentence
    (Kind : Type)
    (water : Kind)
    (created namedAtOpening namedAfter : Kind → Prop)
    (work : created water)
    (opening : ¬ namedAtOpening water)
    (later : namedAfter water)
    : (created water ∧ namedAfter water) ∧ ¬ (∀ x, created x → namedAtOpening x) := by
  exact ⟨⟨work,later⟩,fun all => opening (all _ work)⟩

/-- ST I. 74.3, arg. 3 The final approval and the individual accounts. -/
theorem the_collective_approval_of_the_works_does_not_give_each_daily_account_a_separate_formula_of_approval
    (Kind : Type)
    (initial second : Kind)
    (work good explicitApproval : Kind → Prop)
    (both : work initial ∧ work second)
    (goodness : ∀ x, work x → good x)
    (omissions : ¬ explicitApproval initial ∧ ¬ explicitApproval second)
    : (good initial ∧ good second) ∧ ¬ (∀ x, good x → explicitApproval x) := by
  have day := Lombard.second_day_refutes_goodness_only_if_expressly_named second work good explicitApproval both.2 goodness omissions.2
  exact ⟨⟨goodness _ both.1,day.1⟩,day.2⟩

/-- ST I. 74.3, arg. 4 The spatial sense of hovering. -/
theorem reading_the_spirits_hovering_as_displacement_would_exclude_identifying_its_subject_as_divine
    (Kind : Type)
    (spirit : Kind)
    (divine hovering displaced : Kind → Prop)
    (person : divine spirit)
    (verse : hovering spirit)
    (immaterial : ∀ x, divine x → ¬ displaced x)
    : (hovering spirit ∧ ¬ displaced spirit) ∧ ¬ (∀ x, hovering x → displaced x) := by
  exact ⟨⟨verse,immaterial _ person⟩,fun all => immaterial _ person (all _ verse)⟩

/-- ST I. 74.3, arg. 5 Two clauses and the proposed second making. -/
theorem a_second_act_of_making_an_already_completed_firmament_is_impossible_under_the_objectors_rule
    (Kind : Type)
    (firmament : Kind)
    (finished newMaking narratedAgain : Kind → Prop)
    (first : finished firmament)
    (nextClause : narratedAgain firmament)
    (production : ∀ x, finished x → ¬ newMaking x)
    : (narratedAgain firmament ∧ ¬ newMaking firmament) ∧ ¬ (∀ x, narratedAgain x → newMaking x) := by
  exact ⟨⟨nextClause,production _ first⟩,fun all => production _ first (all _ nextClause)⟩

/-- ST I. 74.3, arg. 6 Parts and boundaries of a day. -/
theorem naming_morning_and_evening_fails_as_an_exhaustive_list_of_the_days_parts_when_noon_is_distinct_from_both
    (Kind : Type)
    (morning noon evening : Kind)
    (part : Kind → Prop)
    (middle : part noon)
    (distinct : noon ≠ morning ∧ noon ≠ evening)
    : (∃ x, part x ∧ x ≠ morning ∧ x ≠ evening) ∧ ¬ (∀ x, part x → x = morning ∨ x = evening) := by
  exact ⟨⟨_,middle,distinct⟩,fun all => (all _ middle).elim distinct.1 distinct.2⟩

/-- ST I. 74.3, arg. 7 An ordinal series and its first term. -/
theorem the_cardinal_one_breaks_a_uniform_series_of_ordinal_names_even_when_it_marks_the_same_position_as_first
    (Kind : Type)
    (one first : Kind)
    (ordinal : Kind → Prop)
    (position : Kind → Nat)
    (form : ¬ ordinal one ∧ ordinal first)
    (initial : position one = 1 ∧ position first = 1)
    : (position one = position first ∧ one ≠ first) ∧ ¬ (∀ x y, position x = position y → (ordinal x ↔ ordinal y)) := by
  have eq := initial.1.trans initial.2.symm
  exact ⟨⟨eq,fun e => form.1 (e ▸ form.2)⟩,fun all => form.1 ((all _ _ eq).mpr form.2)⟩

/-- ST I. 74.3, ad 1 Beginning, Word and the form in an artisan’s mind. -/
theorem the_son_can_be_named_as_beginning_in_one_clause_and_as_exemplary_word_in_another_without_two_principles_of_creation
    (Kind Person : Type)
    (beginning word : Kind)
    (son : Person)
    (names : Kind → Person)
    (usedForFormation : Kind → Prop)
    (opening : names beginning = son)
    (command : names word = son)
    (uses : ¬ usedForFormation beginning ∧ usedForFormation word)
    : (names beginning = names word ∧ beginning ≠ word) ∧ ¬ (∀ x y, names x = names y → (usedForFormation x ↔ usedForFormation y)) := by
  have same := opening.trans command.symm
  exact ⟨⟨same,fun e => uses.1 (e ▸ uses.2)⟩,fun all => uses.1 ((all _ _ same).mpr uses.2)⟩

/-- ST I. 74.3, ad 2 Two further senses of heaven and earth. -/
theorem the_extremes_can_include_a_moving_element_which_is_neither_endpoint_and_the_psalm_can_include_fire_under_earth
    (Kind : Type)
    (medium heaven earth : Kind)
    (toward : Kind → Kind)
    (covered : Kind → Prop)
    (motion : toward medium = heaven ∨ toward medium = earth)
    (reading : ∀ x, (toward x = heaven ∨ toward x = earth) → covered x)
    (middle : medium ≠ heaven ∧ medium ≠ earth)
    : (covered medium ∧ medium ≠ heaven ∧ medium ≠ earth) ∧ ¬ (∀ x, covered x → x = heaven ∨ x = earth) := by
  exact ⟨⟨reading _ motion,middle⟩,fun all => (all _ (reading _ motion)).elim middle.1 middle.2⟩

/-- ST I. 74.3, ad 3 The two objects of the Creator’s benevolence. -/
theorem the_will_to_give_being_and_the_will_to_conserve_its_effect_can_have_one_object_without_a_new_divine_approval
    (Kind : Type)
    (before after : Kind)
    (workExists : Kind → Prop)
    (intention : Kind → Nat)
    (earlier : ¬ workExists before)
    (formed : workExists after)
    (unchanged : intention before = intention after)
    : (before ≠ after ∧ intention before = intention after) ∧ ¬ (∀ x y, ¬ workExists x → workExists y → intention x ≠ intention y) := by
  exact ⟨⟨fun e => earlier (e ▸ formed),unchanged⟩,fun all => all _ _ earlier formed unchanged⟩

/-- ST I. 74.3, ad 3 The Trinitarian reading of creation and formation. -/
theorem two_sets_of_three_expressions_can_refer_to_the_same_three_persons_without_using_the_same_expressions
    (Kind Person : Type)
    (initial formed : Person → Kind)
    (names : Kind → Person)
    (father son spirit : Person)
    (first : ∀ p, names (initial p) = p)
    (second : ∀ p, names (formed p) = p)
    (distinct : father ≠ son ∧ son ≠ spirit)
    : (∀ p, names (initial p) = names (formed p)) ∧ initial father ≠ formed son ∧ initial son ≠ formed spirit := by
  refine ⟨fun p => (first p).trans (second p).symm,?_,?_⟩
  · intro e
    exact distinct.1 ((first _).symm.trans ((congrArg names e).trans (second _)))
  · intro e
    exact distinct.2 ((first _).symm.trans ((congrArg names e).trans (second _)))

/-- ST I. 74.3, ad 3 The withheld approval on day two. -/
theorem the_goodness_of_a_means_for_exposing_land_does_not_make_it_a_primary_work_approved_under_its_own_name
    (Kind : Type)
    (means endWork : Kind)
    (needed primary explicitlyApproved : Kind → Prop)
    (meansUseful : needed means)
    (instrument : ¬ primary means)
    (publicRule : ∀ x, explicitlyApproved x → primary x)
    (land : primary endWork)
    : (needed means ∧ ¬ explicitlyApproved means ∧ means ≠ endWork) ∧ ¬ (∀ x, needed x → explicitlyApproved x) := by
  have no := fun h => instrument (publicRule _ h)
  exact ⟨⟨meansUseful,no,fun e => instrument (e ▸ land)⟩,fun all => no (all _ meansUseful)⟩

/-- ST I. 74.3, ad 3 The wording of Genesis 1:8. -/
theorem both_readings_call_the_day_second_while_only_the_greek_explicitly_approves_its_work_in_genesis_one_eight
    (Kind : Type)
    (hebrew greek : Kind)
    (callsSecond approvesDirectly : Kind → Prop)
    (title : callsSecond hebrew ∧ callsSecond greek)
    (verdict : ¬ approvesDirectly hebrew ∧ approvesDirectly greek)
    : (hebrew ≠ greek ∧ callsSecond hebrew ∧ callsSecond greek) ∧ ¬ (∀ x y, callsSecond x → callsSecond y → (approvesDirectly x ↔ approvesDirectly y)) := by
  exact ⟨⟨fun e => verdict.1 (e ▸ verdict.2),title⟩,fun all => verdict.1 ((all _ _ title.1 title.2).mpr verdict.2)⟩

end Aquinas.Prima
