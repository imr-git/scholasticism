theory Personal_Belonging_And_Accidental_Union
  imports Lombard_Three_Incarnation_Accounts_Arguments Personal_Union
begin

lemma the_garment_comparison_transfers_a_direction_of_change_without_transferring_accidental_union:
  fixes wisdom food ring garment incarnation :: "'case"
    and changed changesReceiver accidental :: "'case \<Rightarrow> bool"
  assumes wisdomCase: "\<not> changed wisdom \<and> changesReceiver wisdom"
    and foodCase: "changed food \<and> changesReceiver food"
    and ringCase: "\<not> changed ring \<and> \<not> changesReceiver ring"
    and cloth: "changed garment \<and> \<not> changesReceiver garment"
    and assumptionCase: "changed incarnation \<and> \<not> changesReceiver incarnation"
    and garmentAccidental: "accidental garment"
    and personal: "\<not> accidental incarnation"
  shows "(changed garment \<and> \<not> changesReceiver garment \<and> accidental garment) \<and> \<not> (changed food \<and> \<not> changesReceiver food) \<and> \<not> ((\<forall> x. changed x \<longrightarrow> \<not> changesReceiver x \<longrightarrow> accidental x))"
proof -
  have a: "(changed garment \<and> \<not> changesReceiver garment) \<and> \<not> (changed wisdom \<and> \<not> changesReceiver wisdom) \<and> \<not> (changed food \<and> \<not> changesReceiver food) \<and> \<not> (changed ring \<and> \<not> changesReceiver ring)"
    by (rule the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer[OF wisdomCase foodCase ringCase cloth])
  with assms show ?thesis by blast
qed

lemma the_resurrected_body_defeats_an_unqualified_inference_from_later_arrival_to_accident:
  fixes body whiteness :: "'addition"
    and later sharesExistence accidental :: "'addition \<Rightarrow> bool"
  assumes restoration: "later body \<and> sharesExistence body"
    and color: "later whiteness \<and> accidental whiteness"
    and commonBeing: "(\<forall> x. sharesExistence x \<longrightarrow> \<not> accidental x)"
  shows "(later whiteness \<and> accidental whiteness) \<and> (later body \<and> \<not> accidental body) \<and> \<not> ((\<forall> x. later x \<longrightarrow> accidental x))"
using assms by blast

lemma belonging_to_the_person_is_a_substantial_alternative_to_changing_the_divine_essence:
  fixes humanity :: "'nature"
    and word :: "'person"
    and assumed inSupposit intrinsic accidental :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
  assumes incarnate: "assumed humanity word"
    and personal: "(\<forall> n p. assumed n p \<longrightarrow> inSupposit n p)"
    and divine: "\<not> intrinsic humanity word"
    and unity: "(\<forall> n p. inSupposit n p \<longrightarrow> assumed n p \<longrightarrow> \<not> accidental n p)"
  shows "(\<not> intrinsic humanity word \<and> \<not> accidental humanity word) \<and> \<not> ((\<forall> n p. \<not> intrinsic n p \<longrightarrow> accidental n p))"
proof -
  have h: "inSupposit humanity word \<and> \<not> intrinsic humanity word" by (rule humanity_belongs_to_the_person[where assumed=assumed]; use assms in blast)
  with assms show ?thesis by blast
qed

lemma the_hand_and_the_axe_exhibit_two_ways_of_being_an_instrument:
  fixes hand axe :: "'thing"
    and instrument belongs :: "'thing \<Rightarrow> bool"
  assumes member: "instrument hand \<and> belongs hand"
    and implement: "instrument axe \<and> \<not> belongs axe"
  shows "((\<exists> x. instrument x \<and> belongs x)) \<and> ((\<exists> x. instrument x \<and> \<not> belongs x)) \<and> \<not> ((\<forall> x. instrument x \<longrightarrow> \<not> belongs x))"
using assms by blast

lemma perfect_humanity_is_a_what_predicate_in_alexanders_decretal:
  fixes human :: "'predicate"
    and answersWhat accidental :: "'predicate \<Rightarrow> bool"
  assumes decree: "answersWhat human"
    and category: "(\<forall> p. accidental p \<longrightarrow> \<not> answersWhat p)"
  shows "\<not> accidental human \<and> \<not> ((\<forall> p. answersWhat p \<longrightarrow> accidental p))"
using assms by blast

lemma the_five_forms_of_concord_together_leave_the_number_of_subjects_undetermined:
  "\<not> (\<forall>(will :: bool \<Rightarrow> unit) (honor :: bool \<Rightarrow> unit) (name :: bool \<Rightarrow> unit)
      (dwells :: bool \<Rightarrow> bool \<Rightarrow> bool) (operates :: bool \<Rightarrow> bool \<Rightarrow> bool).
    will False = will True \<longrightarrow> honor False = honor True \<longrightarrow> name False = name True \<longrightarrow>
    dwells False True \<longrightarrow> operates False True \<longrightarrow> False = True)"
  using concordant_predicates_do_not_identify_subjects by blast

lemma union_in_one_subject_preserves_both_tests_that_confusion_and_separation_fail:
  fixes orthodox confusion separation :: "'account"
    and twoNatures oneSubject :: "'account \<Rightarrow> bool"
  assumes received: "twonatures orthodox \<and> oneSubject orthodox"
    and collapsed: "oneSubject confusion \<and> \<not> twonatures confusion"
    and divided: "twonatures separation \<and> \<not> oneSubject separation"
  shows "(twonatures orthodox \<and> oneSubject orthodox) \<and> \<not> ((\<forall> a. oneSubject a \<longrightarrow> twonatures a)) \<and> \<not> ((\<forall> a. twonatures a \<longrightarrow> oneSubject a))"
using assms by blast

end
