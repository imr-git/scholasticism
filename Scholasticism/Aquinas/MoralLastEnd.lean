namespace Aquinas.MoralLastEnd

/-- I-II.1.1. An act properly human originates in deliberated will. Its end
is an object under whose aspect that particular act is elicited. -/
theorem human_act_for_an_end {Act Good : Type} (human deliberate : Act → Prop)
    (elicited : Act → Good → Prop) (intended : Act → Good → Prop)
    (mastery : ∀ a, human a → deliberate a)
    (will : ∀ a, deliberate a → ∃ g, elicited a g)
    (object : ∀ a g, elicited a g → intended a g) {a} (h : human a) :
    ∃ g, intended a g := by
  obtain ⟨g, hg⟩ := will a (mastery a h)
  exact ⟨g, object a g hg⟩

/-- I-II.1.2. Determination to a particular effect belongs to nonrational
agency too. The source of its direction is natural inclination. -/
theorem nonrational_directed {Agent Effect : Type} (acts rational : Agent → Prop)
    (determined byChoice byInclination : Agent → Effect → Prop)
    (effect : ∀ a, acts a → ∃ e, determined a e)
    (division : ∀ a e, determined a e → byChoice a e ∨ byInclination a e)
    (choice : ∀ a e, byChoice a e → rational a) {a} (ha : acts a) (hn : ¬ rational a) :
    ∃ e, determined a e ∧ byInclination a e := by
  obtain ⟨e, he⟩ := effect a ha
  exact ⟨e, he, (division a e he).resolve_left (fun h => hn (choice a e h))⟩

/-- I-II.1.3. Two accounts of the specification of a voluntary motion:
its active principle and the term of the motion as undergone. -/
theorem specification_by_end {Act End Species : Type} (a : Act)
    (intended principle terminus : Act → End) (formalSpecies : End → Species)
    (active passive : Act → Species)
    (source : principle a = intended a) (term : terminus a = intended a)
    (fromSource : active a = formalSpecies (principle a))
    (fromTerm : passive a = formalSpecies (terminus a)) :
    active a = formalSpecies (intended a) ∧ passive a = formalSpecies (intended a) := by
  exact ⟨fromSource.trans (congrArg formalSpecies source), fromTerm.trans (congrArg formalSpecies term)⟩

/-- I-II.1.4. The two orders are distinct. The dependence premisses concern
essentially ordered means and ends. They do not assert well-foundedness of
an arbitrary sequence of things desired. -/
theorem first_in_both_orders {E : Type} (ultimate firstMeans : E → Prop)
    {desire begins : Prop}
    (intention : (¬ ∃ e, ultimate e) → ¬ desire)
    (execution : (¬ ∃ e, firstMeans e) → ¬ begins)
    (d : desire) (b : begins) : (∃ e, ultimate e) ∧ ∃ e, firstMeans e := by
  exact ⟨Classical.byContradiction (fun h => intention h d),
    Classical.byContradiction (fun h => execution h b)⟩

/-- I-II.1.5. The completeness argument. Two independently final goods
would each leave an object of appetite outside the other's perfection. -/
theorem no_independent_last_ends {G : Type} (ultimate desired : G → Prop)
    (within : G → G → Prop)
    (pursued : ∀ g, ultimate g → desired g)
    (complete : ∀ g, ultimate g → ∀ x, desired x → within x g)
    {x y} (hx : ultimate x) (outside : ¬ within y x) : ¬ ultimate y :=
  fun hy => outside (complete x hx y (pursued y hy))

/-- I-II.1.6. An incipient perfection refers to its consummation. The final
good itself can be desired for its own sake. -/
theorem every_desire_for_last_end {G : Type} (last : G) (desired incipient : G → Prop)
    (forSake : G → G → Prop)
    (goods : ∀ g, desired g → g = last ∨ incipient g)
    (completion : ∀ g, incipient g → forSake g last) (forItself : forSake last last)
    {g} (h : desired g) : forSake g last := by
  cases goods g h with
  | inl eq => exact eq ▸ forItself
  | inr part => exact completion g part

/-- I-II.1.7. Agreement in the aspect of the end is consistent with
actually incompatible identifications of the thing furnishing it. -/
theorem common_aspect_different_objects {Person Good Aspect : Type}
    (chosen : Person → Good) (asChosen : Person → Good → Aspect) (fullness : Aspect)
    (formal : ∀ p, asChosen p (chosen p) = fullness) {rich pleasureSeeker : Person}
    {wealth pleasure : Good} (r : chosen rich = wealth)
    (p : chosen pleasureSeeker = pleasure) (different : wealth ≠ pleasure) :
    asChosen rich (chosen rich) = asChosen pleasureSeeker (chosen pleasureSeeker) ∧
      chosen rich ≠ chosen pleasureSeeker :=
  ⟨(formal rich).trans (formal pleasureSeeker).symm, fun h => different (r.symm.trans (h.trans p))⟩

/-- I-II.1.8. The reality sought is common. The manner of attaining that
reality through knowledge and love of God presupposes rational nature. -/
theorem common_object_distinct_attainment {Being Good : Type} (god : Good)
    (lastObject : Being → Good) (rational knowsAndLoves : Being → Prop)
    (creation : ∀ b, lastObject b = god)
    (mode : ∀ b, knowsAndLoves b → rational b)
    {human other} (h : knowsAndLoves human) (o : ¬ rational other) :
    lastObject human = lastObject other ∧ knowsAndLoves human ∧ ¬ knowsAndLoves other :=
  ⟨(creation human).trans (creation other).symm, h, fun k => o (mode other k)⟩

end Aquinas.MoralLastEnd
