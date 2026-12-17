theory Adoption_And_The_Natural_Son
  imports Lombard_Adoration_And_Natural_Sonship_Arguments Adoption_And_Predestination
begin

lemma a_creator_can_give_an_heir_a_good_outside_the_reach_of_the_heirs_nature:
  fixes heir :: "'person"
    and natureGift graceGift :: "'good"
    and fromCreator dueByNature admitted :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes creation: "fromCreator heir natureGift"
    and naturalTitle: "dueBynature heir natureGift"
    and beyond: "\<not> dueBynature heir graceGift"
    and gift: "admitted heir graceGift"
  shows "natureGift \<noteq> graceGift \<and> (fromCreator heir natureGift \<and> admitted heir graceGift) \<and> \<not> ((\<forall> g. admitted heir g \<longrightarrow> dueBynature heir g))"
using assms by blast

lemma communication_of_a_perfection_does_not_require_a_deficiency_in_the_giver:
  fixes son recipient :: "'person"
    and natural adopted :: "'person \<Rightarrow> bool"
    and likeSon :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes byNature: "natural son"
    and byGift: "adopted recipient"
    and pattern: "(\<forall> x. adopted x \<longrightarrow> likeSon x son)"
    and participation: "(\<forall> x. adopted x \<longrightarrow> \<not> natural x)"
  shows "likeSon recipient son \<and> son \<noteq> recipient \<and> \<not> (((\<exists> x. adopted x)) \<longrightarrow> \<not> (\<exists> x. natural x))"
using assms by blast

lemma a_shared_spiritual_inheritance_can_be_received_while_the_giver_lives:
  fixes father first second :: "'person"
    and gift :: "'good"
    and enjoysWhole :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and alive :: "'person \<Rightarrow> bool"
  assumes living: "alive father"
    and retains: "enjoysWhole father gift"
    and firstHeir: "enjoysWhole first gift"
    and secondHeir: "enjoysWhole second gift"
    and separate: "first \<noteq> second"
  shows "((\<exists> x y. x \<noteq> y \<and> enjoysWhole x gift \<and> enjoysWhole y gift)) \<and> \<not> (enjoysWhole first gift \<longrightarrow> \<not> enjoysWhole father gift) \<and> \<not> (enjoysWhole second gift \<longrightarrow> \<not> alive father)"
proof -
  have pair: "\<exists>x y. x \<noteq> y \<and> enjoysWhole x gift \<and> enjoysWhole y gift"
    by (rule exI[where x=first], rule exI[where x=second], use separate firstHeir secondHeir in blast)
  with firstHeir secondHeir retains living show ?thesis by blast
qed

lemma the_gloss_changes_the_mode_of_presence_when_faith_gives_way_to_vision:
  fixes before after :: "'time"
    and lives byFaith byVision :: "'time \<Rightarrow> bool"
  assumes ever: "(\<forall> t. lives t)"
    and faith: "byFaith before"
    and sight: "byVision after"
    and modes: "(\<forall> t. byVision t \<longrightarrow> \<not> byFaith t)"
  shows "before \<noteq> after \<and> \<not> byFaith after \<and> lives after \<and> \<not> ((\<forall> t. \<not> byFaith t \<longrightarrow> \<not> lives t))"
using assms by blast

lemma predestination_to_adoption_has_an_heir_when_the_decree_is_effective:
  fixes ordained graced adopted fit heir :: "'person \<Rightarrow> bool"
    and recipient :: "'person"
  assumes ephesians: "ordained recipient"
    and efficacy: "(\<forall> x. ordained x \<longrightarrow> graced x)"
    and participation: "(\<forall> x. graced x \<longrightarrow> adopted x)"
    and inheritance: "(\<forall> x. adopted x \<longrightarrow> heir x)"
    and enabling: "(\<forall> x. graced x \<longrightarrow> fit x)"
  shows "(\<exists> x. ordained x \<and> adopted x \<and> fit x \<and> heir x)"
proof -
  have gift: "graced recipient" using efficacy ephesians by blast
  have recipient: "adopted recipient \<and> fit recipient \<and> heir recipient"
    by (rule grace_makes_the_adopted_recipient_fit_for_the_inheritance[where p=recipient and graced=graced and adopted=adopted and fit=fit and heir=heir, OF gift participation inheritance], use enabling in blast)
  with ephesians show ?thesis by blast
qed

lemma a_shared_numerical_nature_can_ground_one_exterior_work_without_transmitting_personal_generation:
  fixes father son spirit :: "'person"
    and adoption :: "'effect"
    and nature :: "'person \<Rightarrow> 'nature"
    and power :: "'nature \<Rightarrow> 'power"
    and works :: "'power \<Rightarrow> 'effect \<Rightarrow> bool"
    and generates :: "'person \<Rightarrow> bool"
  assumes one: "nature father = nature son"
    and same: "nature father = nature spirit"
    and external: "works (power (nature father)) adoption"
    and personal: "generates father"
    and other: "\<not> generates son"
  shows "(works (power (nature father)) adoption \<and> works (power (nature son)) adoption \<and> works (power (nature spirit)) adoption) \<and> father \<noteq> son"
proof -
  let ?w = "\<lambda>p. works (power (nature p))"
  have s: "?w father = ?w son" using one by simp
  have t: "?w father = ?w spirit" using same by simp
  show ?thesis by (rule adoption_as_a_created_effect_is_common_to_the_three[where works="?w" and generates=generates and adoption=adoption and father=father and son=son and spirit=spirit, OF s t external personal other])
qed

lemma sharing_a_father_with_christ_leaves_his_natural_generation_personal:
  fixes father son spirit disciple :: "'person"
    and begets adopts :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes natural: "begets father son"
    and commonFather: "adopts father disciple"
    and commonWork: "adopts spirit disciple"
    and personal: "\<not> begets spirit son"
  shows "(begets father son \<and> adopts father disciple) \<and> \<not> ((\<forall> p. adopts p disciple \<longrightarrow> begets p son)) \<and> father \<noteq> spirit"
using assms by blast

lemma appropriating_source_exemplar_and_impression_preserves_the_common_effect:
  fixes father son spirit :: "'person"
    and benefit :: "'effect"
    and works author exemplar imprints :: "'person \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes common: "(\<forall> p. (p = father \<or> p = son \<or> p = spirit) \<longrightarrow> works p benefit)"
    and origin: "author father benefit"
    and image: "exemplar son benefit"
    and impression: "imprints spirit benefit"
    and distinct: "father \<noteq> son"
  shows "(author father benefit \<and> exemplar son benefit \<and> imprints spirit benefit) \<and> works son benefit \<and> works spirit benefit \<and> \<not> ((\<forall> p. (p = father \<or> p = son \<or> p = spirit) \<longrightarrow> works p benefit \<longrightarrow> p = father))"
using assms by blast

lemma gracious_regeneration_can_be_called_birth_without_being_natural_generation:
  fixes word child :: "'person"
    and naturalSon madeSon regenerated calledBegotten :: "'person \<Rightarrow> bool"
  assumes creed: "naturalSon word"
    and unmade: "\<not> madeSon word"
    and john: "madeSon child"
    and james: "regenerated child"
    and analogy: "(\<forall> x. regenerated x \<longrightarrow> calledBegotten x)"
    and distinction: "(\<forall> x. madeSon x \<longrightarrow> \<not> naturalSon x)"
  shows "naturalSon word \<and> word \<noteq> child \<and> calledBegotten child \<and> \<not> naturalSon child \<and> \<not> ((\<forall> x. calledBegotten x \<longrightarrow> naturalSon x))"
using assms by blast

lemma formal_intellectual_and_charitable_likeness_can_be_strictly_nested:
  fixes house pupil child :: "'creature"
    and formal rational charity adopted heir :: "'creature \<Rightarrow> bool"
  assumes houseForm: "formal house"
    and material: "\<not> rational house"
    and pupilMind: "rational pupil"
    and noUnion: "\<not> charity pupil"
    and gift: "adopted child"
    and formRule: "(\<forall> x. rational x \<longrightarrow> formal x)"
    and adoption: "(\<forall> x. adopted x \<longleftrightarrow> rational x \<and> charity x)"
    and inheritance: "(\<forall> x. adopted x \<longrightarrow> heir x)"
  shows "(formal house \<and> \<not> rational house) \<and> (formal pupil \<and> rational pupil \<and> \<not> adopted pupil) \<and> (formal child \<and> rational child \<and> charity child \<and> heir child)"
proof -
  have rule1: "adopted x = (rational x \<and> charity x)" for x using adoption by blast
  have rule2: "rational x \<Longrightarrow> formal x" for x using formRule by blast
  have prior: "(\<forall>x. adopted x \<longrightarrow> rational x \<and> formal x) \<and> formal pupil \<and> \<not> adopted pupil"
    by (rule the_charity_of_adoption_exceeds_natural_intellectual_likeness[where adopted=adopted and charity=charity and rational=rational and likeness=formal and p=pupil, OF rule1 rule2 pupilMind noUnion])
  have learner: "formal pupil \<and> \<not> adopted pupil" using prior by blast
  have child: "formal child \<and> rational child \<and> charity child \<and> heir child" using adoption formRule gift inheritance by blast
  from houseForm material learner pupilMind child show ?thesis by blast
qed

lemma priority_in_receiving_adoption_does_not_restrict_adoptive_filiation_to_angels:
  fixes angel human :: "'creature"
    and whenGiven :: "'creature \<Rightarrow> nat"
    and receives :: "'creature \<Rightarrow> bool"
  assumes first: "whenGiven angel < whenGiven human"
    and angelic: "receives angel"
    and later: "receives human"
  shows "receives angel \<and> receives human \<and> angel \<noteq> human \<and> \<not> ((\<forall> x. receives x \<longrightarrow> x = angel))"
proof -
  have apart: "angel \<noteq> human" using first by auto
  with angelic later show ?thesis by blast
qed

lemma universal_capacity_of_rational_creatures_and_partial_reception_of_grace_are_consistent:
  fixes someHeir another :: "'creature"
    and rational capable receives :: "'creature \<Rightarrow> bool"
  assumes scope: "(\<forall> x. rational x \<longleftrightarrow> capable x)"
    and qualification: "(\<forall> x. receives x \<longrightarrow> capable x)"
    and one: "receives someHeir"
    and mind: "rational another"
    and lack: "\<not> receives another"
  shows "((\<forall> x. receives x \<longrightarrow> rational x)) \<and> capable another \<and> someHeir \<noteq> another \<and> \<not> ((\<forall> x. rational x \<longrightarrow> receives x))"
using assms by blast

lemma predicating_a_union_of_the_human_nature_does_not_supply_a_second_filial_subject:
  fixes word man :: "'person"
    and flesh :: "'nature"
    and bearer :: "'nature \<Rightarrow> 'person"
    and united :: "'nature \<Rightarrow> bool"
    and natural participated adopted :: "'person \<Rightarrow> bool"
  assumes personalUnion: "word = man"
    and subject: "bearer flesh = man"
    and assumed: "united flesh"
    and sonship: "natural word"
    and proper: "(\<forall> p. natural p \<longrightarrow> \<not> participated p)"
    and likeness: "(\<forall> p. adopted p \<longrightarrow> participated p)"
  shows "united flesh \<and> natural (bearer flesh) \<and> \<not> adopted (bearer flesh) \<and> \<not> ((\<forall> n. united n \<longrightarrow> adopted (bearer n)))"
proof -
  have noPart: "natural p \<Longrightarrow> \<not> participated p" for p using proper by blast
  have byPart: "adopted p \<Longrightarrow> participated p" for p using likeness by blast
  have prior: "natural man \<and> \<not> adopted man"
    by (rule one_natural_son_cannot_be_adopted_under_another_designation[where word=word and man=man and natural=natural and participated=participated and adopted=adopted, OF personalUnion sonship noPart byPart])
  have excluded: "\<not> adopted (bearer flesh)" using prior subject by simp
  have isSon: "natural (bearer flesh)" using prior subject by simp
  from assumed isSon excluded show ?thesis by blast
qed

lemma one_gratuitous_principle_can_yield_union_in_christ_and_adoption_in_another:
  fixes sonAt :: "'time \<Rightarrow> bool" and unionGift baptismalGift :: "'gift"
    and source :: "'gift \<Rightarrow> 'cause" and makesAdoptive earnedBefore :: "'gift \<Rightarrow> bool"
    and graceOfUnion habitualGrace :: bool
  assumes alwaysSon: "\<forall>t. sonAt t" and change: "makesAdoptive unionGift \<longrightarrow> (\<exists>t. \<not> sonAt t)"
    and unionGrace: graceOfUnion and fullness: habitualGrace and disciple: "makesAdoptive baptismalGift"
    and oneInitiative: "source unionGift = source baptismalGift"
    and gratuitous: "\<not> earnedBefore unionGift \<and> \<not> earnedBefore baptismalGift"
  shows "(graceOfUnion \<and> habitualGrace \<and> \<not> makesAdoptive unionGift) \<and>
    (makesAdoptive baptismalGift \<and> \<not> earnedBefore unionGift \<and> \<not> earnedBefore baptismalGift) \<and>
    \<not> (\<exists>kindBySource. \<forall>g. makesAdoptive g \<longleftrightarrow> kindBySource (source g))"
proof -
  have prior: "graceOfUnion \<and> \<not> makesAdoptive unionGift \<and> \<not> (graceOfUnion \<longrightarrow> makesAdoptive unionGift)"
    by (rule perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union[where son=sonAt and adopted="makesAdoptive unionGift" and graced=graceOfUnion, OF alwaysSon change unionGrace])
  have no: "\<not> makesAdoptive unionGift" using prior by blast
  have distinguish: "\<not> (\<exists>k. \<forall>g. makesAdoptive g \<longleftrightarrow> k (source g))"
  proof
    assume "\<exists>k. \<forall>g. makesAdoptive g \<longleftrightarrow> k (source g)"
    then obtain k where eq: "\<forall>g. makesAdoptive g \<longleftrightarrow> k (source g)" by blast
    from eq disciple have "k (source baptismalGift)" by blast
    with oneInitiative have "k (source unionGift)" by simp
    with eq no show False by blast
  qed
  with prior fullness disciple gratuitous show ?thesis by blast
qed

lemma service_according_to_a_nature_leaves_sonship_predicated_of_the_person:
  fixes flesh :: "'nature"
    and bearer :: "'nature \<Rightarrow> 'person"
    and serves :: "'nature \<Rightarrow> bool"
    and natural participated adopted :: "'person \<Rightarrow> bool"
  assumes service: "serves flesh"
    and son: "natural (bearer flesh)"
    and proper: "(\<forall> p. natural p \<longrightarrow> \<not> participated p)"
    and likeness: "(\<forall> p. adopted p \<longrightarrow> participated p)"
  shows "serves flesh \<and> \<not> adopted (bearer flesh) \<and> \<not> ((\<forall> n. serves n \<longrightarrow> adopted (bearer n)))"
using assms by blast

lemma allowing_a_second_subject_removes_the_inference_from_the_words_natural_sonship:
  shows "\<exists>natural adopted :: bool \<Rightarrow> bool. natural True \<and> \<not> adopted True \<and> adopted False \<and> (\<forall>x. natural x \<longrightarrow> \<not> adopted x)"
proof -
  have model: "(True = True \<and> True \<noteq> False \<and> False = False \<and> (\<forall>x::bool. x = True \<longrightarrow> x \<noteq> False))" by simp
  show ?thesis by (rule exI[where x="\<lambda>x::bool. x = True"], rule exI[where x="\<lambda>x::bool. x = False"], rule model)
qed

lemma sharing_the_object_of_fruition_need_not_identify_the_acts_of_enjoyment:
  fixes giver recipient :: "'person" and own shared :: "'act" and subject :: "'act \<Rightarrow> 'person"
    and objectOf :: "'act \<Rightarrow> 'good" and god :: "'good"
    and admits :: "'person \<Rightarrow> 'good \<Rightarrow> bool" and enjoys :: "'act \<Rightarrow> bool"
  assumes distinct: "giver \<noteq> recipient" and divineAct: "subject own = giver"
    and createdAct: "subject shared = recipient" and divineObject: "objectOf own = god"
    and gift: "admits recipient god" and participation: "\<forall>g. admits recipient g \<longrightarrow> objectOf shared = g \<and> enjoys shared"
    and beatitude: "enjoys own"
  shows "(enjoys own \<and> enjoys shared \<and> objectOf own = objectOf shared) \<and> own \<noteq> shared"
proof -
  from participation gift have "objectOf shared = god \<and> enjoys shared" by blast
  with distinct divineAct createdAct divineObject beatitude show ?thesis by auto
qed

end
