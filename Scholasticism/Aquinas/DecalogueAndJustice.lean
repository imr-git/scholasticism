import Scholasticism.Aquinas.FilialPietyAndBeatitude

namespace Aquinas.DecalogueAndJustice

inductive Creditor where
  | god | parent | neighbor
  deriving DecidableEq, Repr

def tableOfDebts : List Creditor :=
  [.god, .god, .god, .parent, .neighbor, .neighbor, .neighbor, .neighbor, .neighbor, .neighbor]

/-- II-II.122.1, co. Within Aquinas’s division of the Decalogue, three precepts concern religion, one concerns filial piety, and six concern justice toward others. -/
theorem the_ten_precepts_express_three_one_and_six_relations_of_debt :
    ((tableOfDebts.filter (fun x => decide (x = .god))).length, (tableOfDebts.filter (fun x => decide (x = .parent))).length, (tableOfDebts.filter (fun x => decide (x = .neighbor))).length) = (3, 1, 6) := by decide

/-- II-II.122.2, co.. The first exclusion removes a principal impediment to the formation of the will toward God. -/
theorem removing_false_worship_prepares_the_will_for_true_religion
    {A : Type}
    (adheresToFalseGod obstructsTrueWorship formedInTrueWorship : A → Prop)
    (disposition : A)
    (allegiance : adheresToFalseGod disposition)
    (impediment : ∀ a, adheresToFalseGod a → obstructsTrueWorship a)
    (formation : ∀ a, formedInTrueWorship a → ¬ obstructsTrueWorship a) :
    ¬ formedInTrueWorship disposition := fun h => formation disposition h (impediment disposition allegiance)

/-- II-II.122.3, co.. Aquinas orders the exclusions of superstition and irreverence by their roles in the learner’s formation. -/
theorem accepting_the_one_worshipped_precedes_honoring_that_one_duly
    {A : Type}
    (presupposes precedesInInstruction : A → A → Prop)
    (dueReverence rightRecipient : A)
    (order : presupposes dueReverence rightRecipient)
    (pedagogy : ∀ a c, presupposes a c → precedesInInstruction c a) :
    precedesInInstruction rightRecipient dueReverence := pedagogy dueReverence rightRecipient order

/-- II-II.122.4, co.. In Aquinas’s reading of Exodus 20 the seventh day is a sensible sign recalling creation and directing the worshipper to attend to God. -/
theorem the_sabbath_signifies_divine_rest_through_a_time_set_apart
    {D : Type}
    (recallsRest setApart permitsLeisureForWorship : D → Prop)
    (seventh : D)
    (sign : recallsRest seventh)
    (appointment : setApart seventh)
    (use : ∀ d, setApart d → permitsLeisureForWorship d) :
    recallsRest seventh ∧ permitsLeisureForWorship seventh := ⟨sign, use seventh appointment⟩

/-- II-II.122.5, co.. Parents occupy the first place among human creditors in virtue of their particular relation to the child’s origin. -/
theorem the_parental_precept_connects_the_first_table_to_neighbor_love
    {P : Type}
    (proximateOrigin neighbor specialDebt : P → Prop)
    (parent : P)
    (origin : proximateOrigin parent)
    (human : neighbor parent)
    (piety : ∀ p, proximateOrigin p → specialDebt p) :
    ∃ p, neighbor p ∧ specialDebt p := ⟨parent, human, piety parent origin⟩

/-- II-II.122.6, co.. The remaining precepts direct actions toward others generally, including those outside the special relation of piety. -/
theorem general_justice_extends_to_neighbors_without_a_special_family_tie
    {P : Type}
    (neighbor relative owedOrdinaryJustice : P → Prop)
    (stranger : P)
    (human : neighbor stranger)
    (unrelated : ¬ relative stranger)
    (common : ∀ p, neighbor p → owedOrdinaryJustice p) :
    ∃ p, owedOrdinaryJustice p ∧ ¬ relative p := ⟨stranger, common stranger human, unrelated⟩

end Aquinas.DecalogueAndJustice
