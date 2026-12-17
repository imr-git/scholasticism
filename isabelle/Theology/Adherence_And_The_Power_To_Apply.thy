theory Adherence_And_The_Power_To_Apply
  imports Lombard_Consent_And_Free_Judgment_Arguments Moral_Consent
begin

lemma approval_of_a_presented_good_adds_something_beyond_bare_judgment:
  fixes considered accepted :: "'act"
    and consents appetitive judges :: "'act \<Rightarrow> bool"
    and adheres approves :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
  assumes application: "(\<forall> a. consents a \<longrightarrow> (\<exists> g. adheres a g \<and> approves a g))"
    and inclination: "(\<forall> a g. adheres a g \<longrightarrow> approves a g \<longrightarrow> appetitive a)"
    and decision: "consents accepted"
    and bare: "judges considered"
    and dislikes: "(\<forall> g. \<not> approves considered g)"
  shows "((\<exists> g. adheres accepted g \<and> appetitive accepted)) \<and> \<not> consents considered \<and> \<not> ((\<forall> a. judges a \<longrightarrow> consents a))"
proof -
  have h: "\<exists> g. adheres accepted g \<and> appetitive accepted" by (rule consent_as_appetitive_adherence[where consent=consents and approves=approves, OF application inclination decision])
  with application bare dislikes show ?thesis by blast
qed

lemma a_sensory_analogy_for_appetitive_experience_does_not_transfer_the_requirement_of_bodily_presence:
  fixes now later :: "'occasion"
    and present senses imagines graspsForm pleased :: "'occasion \<Rightarrow> bool"
  assumes perception: "(\<forall> t. senses t \<longrightarrow> present t)"
    and initialView: "senses now \<and> graspsForm now"
    and away: "\<not> present later"
    and likeness: "imagines later"
    and universal: "graspsForm later"
    and adherence: "pleased later"
  shows "(present now \<and> \<not> senses later) \<and> (imagines later \<and> graspsForm later) \<and> \<not> ((\<forall> t. pleased t \<longrightarrow> senses t))"
using assms by blast

lemma including_the_will_under_reason_preserves_the_difference_between_consent_and_intellectual_assent:
  fixes will intellect :: "'faculty"
    and consent assent :: "'act"
    and broadReason :: "'faculty \<Rightarrow> bool"
    and seat mover :: "'act \<Rightarrow> 'faculty"
  assumes included: "broadReason will \<and> broadReason intellect"
    and adhesion: "seat consent = will"
    and intellectSeat: "seat assent = intellect"
    and voluntary: "mover assent = will"
    and faculties: "will \<noteq> intellect"
  shows "(broadReason (seat consent) \<and> broadReason (seat assent)) \<and> seat consent \<noteq> seat assent \<and> mover assent \<noteq> seat assent"
using assms by metis

lemma the_animal_can_be_moved_to_a_determinate_object_without_applying_its_own_appetite:
  fixes beast :: "'subject"
    and animal desires applies controls consents directed :: "'subject \<Rightarrow> bool"
  assumes specimen: "animal beast"
    and instinct: "(\<forall> x. animal x \<longrightarrow> desires x \<and> \<not> controls x)"
    and application: "(\<forall> x. consents x \<longrightarrow> applies x)"
    and mastery: "(\<forall> x. applies x \<longrightarrow> controls x)"
    and fixed: "directed beast"
  shows "(directed beast \<and> desires beast \<and> \<not> applies beast) \<and> \<not> ((\<forall> x. directed x \<longrightarrow> consents x))"
proof -
  have h: "desires beast \<and> \<not> consents beast" by (rule instinctive_appetite_is_not_consent[where beast=animal and applies=applies and controls=controls, OF specimen instinct application mastery])
  with instinct specimen mastery fixed show ?thesis by blast
qed

lemma the_stick_that_touches_the_stone_and_the_person_that_applies_it_have_distinct_roles:
  fixes holder stick stone :: "'thing"
    and touches controls :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and applies :: "'thing \<Rightarrow> 'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes contact: "touches stick stone"
    and applied: "applies holder stick stone"
    and mastery: "(\<forall> a b c. applies a b c \<longrightarrow> controls a b)"
    and instrument: "\<not> controls stick stick"
  shows "controls holder stick \<and> holder \<noteq> stick \<and> \<not> ((\<forall> t target. touches t target \<longrightarrow> applies t t target))"
using assms by metis

datatype cause_of_hardening = Fired_Brick | Frozen_Water

lemma removing_heat_leaves_the_cold_route_to_hardening_open:
  shows "(\<forall>c. c = Fired_Brick \<or> c = Frozen_Water) \<and> (\<exists>c. c = Frozen_Water \<and> c \<noteq> Fired_Brick)"
proof
  show "\<forall>c. c = Fired_Brick \<or> c = Frozen_Water" by (metis cause_of_hardening.exhaust)
  show "\<exists>c. c = Frozen_Water \<and> c \<noteq> Fired_Brick" by auto
qed

lemma acting_from_passion_leaves_distinct_questions_about_resistance_consent_and_execution:
  fixes resisted accepted instinctive :: "'episode"
    and suggested moved agrees deed charged :: "'episode \<Rightarrow> bool"
  assumes first: "suggested resisted \<and> moved resisted"
    and withheld: "\<not> agrees resisted"
    and second: "agrees accepted"
    and notDone: "\<not> deed accepted"
    and imputation: "(\<forall> e. agrees e \<longrightarrow> charged e)"
    and impulse: "deed instinctive \<and> \<not> agrees instinctive"
  shows "((\<exists> e. suggested e \<and> moved e \<and> \<not> agrees e)) \<and> ((\<exists> e. charged e \<and> \<not> deed e)) \<and> \<not> ((\<forall> e. moved e \<longrightarrow> agrees e)) \<and> \<not> ((\<forall> e. deed e \<longrightarrow> agrees e))"
proof -
  have prior: "(\<exists> e. suggested e \<and> moved e \<and> \<not> agrees e) \<and> (\<exists> e. charged e \<and> \<not> deed e) \<and> \<not> (\<forall> e. moved e \<longrightarrow> agrees e)"
    by (rule an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution[where resisted=resisted and assented=accepted and suggested=suggested and moved=moved and reasonAgrees=agrees and deed=deed and imputed=charged, OF first withheld second notDone imputation])
  with impulse show ?thesis by blast
qed

end
