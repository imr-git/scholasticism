theory One_Ground_Of_Honor_And_The_Scope_Of_Sacrifice_Disputed
  imports Direct_Worship_And_Commanded_Mercy_Disputed Religion_As_Virtue
begin

lemma a_plurality_of_attributes_yields_distinct_virtues_only_if_it_distinguishes_the_formal_object:
  fixes formalAspect :: "'a \<Rightarrow> 'r"
    and virtueKind :: "'a \<Rightarrow> 'k"
    and consideredOne consideredTwo :: "'a"
  assumes "formalAspect consideredOne \<noteq> formalAspect consideredTwo"
    "\<forall> a b. virtueKind a = virtueKind b \<longrightarrow> formalAspect a = formalAspect b"
  shows "virtueKind consideredOne \<noteq> virtueKind consideredTwo"
  using assms by blast

lemma prayer_and_vow_are_distinct_acts_named_within_the_same_list_of_religious_works:
  fixes religiousWork :: "'a \<Rightarrow> bool"
    and prayer vow :: "'a"
  assumes "religiousWork prayer"
    "religiousWork vow"
    "prayer \<noteq> vow"
  shows "\<not> (\<forall> a b. religiousWork a \<longrightarrow> religiousWork b \<longrightarrow> a = b)"
  using assms by blast

lemma the_objection_about_an_image_requires_the_ground_of_adoration_to_end_at_the_material_representation:
  fixes reasonOfAdoration :: "'a \<Rightarrow> 'r"
    and virtueKind :: "'a \<Rightarrow> 'k"
    and beforeImage directAdoration :: "'a"
  assumes "reasonOfAdoration beforeImage \<noteq> reasonOfAdoration directAdoration"
    "\<forall> a b. virtueKind a = virtueKind b \<longrightarrow> reasonOfAdoration a = reasonOfAdoration b"
  shows "virtueKind beforeImage \<noteq> virtueKind directAdoration"
  using assms by blast

lemma the_profession_in_ephesians_refers_two_genuine_acts_of_worship_to_the_same_god:
  fixes professedGod :: "'a \<Rightarrow> 'g"
    and trueAct :: "'a \<Rightarrow> bool"
    and firstAct secondAct :: "'a"
    and god :: "'g"
  assumes "trueAct firstAct"
    "trueAct secondAct"
    "\<forall> a. trueAct a \<longrightarrow> professedGod a = god"
  shows "professedGod firstAct = professedGod secondAct"
  using assms by blast

lemma the_single_principle_of_creation_and_governance_specifies_one_worship_in_the_reply_on_the_trinity:
  fixes formalReason :: "'a \<Rightarrow> 'r"
    and kindOfWorship :: "'a \<Rightarrow> 'k"
    and forCreation forGovernance :: "'a"
  assumes "formalReason forCreation = formalReason forGovernance"
    "\<forall> a b. formalReason a = formalReason b \<longrightarrow> kindOfWorship a = kindOfWorship b"
  shows "kindOfWorship forCreation = kindOfWorship forGovernance"
  using assms by (rule creation_and_governance_share_one_formal_ground_of_reverence)

lemma the_same_profession_of_excellence_and_subjection_can_be_described_as_worship_and_service:
  fixes acknowledgesExcellence expressesSubjection worship service :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "acknowledgesExcellence act"
    "expressesSubjection act"
    "\<forall> a. acknowledgesExcellence a \<longrightarrow> worship a"
    "\<forall> a. expressesSubjection a \<longrightarrow> service a"
  shows "\<exists> a. worship a \<and> service a"
  using assms by blast

lemma when_an_image_is_regarded_as_an_image_the_terminus_of_its_veneration_is_the_one_represented:
  fixes represented veneratedThrough :: "'i \<Rightarrow> 'p"
    and imageOfChrist :: "'i"
    and christ :: "'p"
  assumes "represented imageOfChrist = christ"
    "\<forall> i. veneratedThrough i = represented i"
  shows "veneratedThrough imageOfChrist = christ"
  using assms by blast

lemma augustines_broad_sense_of_sacrifice_covers_works_ordered_to_communion_with_god:
  fixes virtuous directedToCommunion trueSacrifice belongsToReligion :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. virtuous a \<longrightarrow> directedToCommunion a"
    "\<forall> a. directedToCommunion a \<longrightarrow> trueSacrifice a"
    "\<forall> a. trueSacrifice a \<longrightarrow> belongsToReligion a"
  shows "\<forall> a. virtuous a \<longrightarrow> belongsToReligion a"
  using assms by blast

lemma the_pauline_precept_can_extend_divine_glory_as_an_end_to_the_ordinary_works_it_covers:
  fixes underPrecept directedToGlory relatedToReligion :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. underPrecept a \<longrightarrow> directedToGlory a"
    "\<forall> a. directedToGlory a \<longrightarrow> relatedToReligion a"
  shows "\<forall> a. underPrecept a \<longrightarrow> relatedToReligion a"
  using assms by blast

lemma the_analogy_between_honor_and_love_requires_an_additional_principle_of_individuation:
  fixes loveKind :: "'p \<Rightarrow> 'l"
    and honorKind :: "'p \<Rightarrow> 'h"
    and god neighbor :: "'p"
  assumes "loveKind god = loveKind neighbor"
    "\<forall> p q. loveKind p = loveKind q \<longrightarrow> honorKind p = honorKind q"
  shows "honorKind god = honorKind neighbor"
  using assms by blast

lemma the_list_of_parts_of_justice_assigns_religion_a_place_distinct_from_another_part:
  fixes placeInDivision :: "'v \<Rightarrow> 'k"
    and religion piety :: "'v"
  assumes "placeInDivision religion \<noteq> placeInDivision piety"
  shows "religion \<noteq> piety"
  using assms by blast

lemma the_work_called_sacrifice_by_dedication_can_retain_the_immediate_object_of_another_virtue:
  fixes directedToReverence broadSacrifice elicitedByReligion :: "'a \<Rightarrow> bool"
    and workOfMercy :: "'a"
  assumes "directedToReverence workOfMercy"
    "\<forall> a. directedToReverence a \<longrightarrow> broadSacrifice a"
    "\<not> elicitedByReligion workOfMercy"
  shows "\<exists> a. broadSacrifice a \<and> \<not> elicitedByReligion a"
  using assms by blast

lemma a_command_reaching_every_dedicated_act_does_not_make_religion_elicit_every_such_act:
  fixes directedToGlory commandedByReligion elicitedByReligion :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "directedToGlory work"
    "\<forall> a. directedToGlory a \<longrightarrow> commandedByReligion a"
    "\<not> elicitedByReligion work"
  shows "\<not> (\<forall> a. commandedByReligion a \<longrightarrow> elicitedByReligion a)"
  using assms by blast

lemma creaturely_participation_in_goodness_does_not_communicate_the_divine_excellence_that_specifies_honor:
  fixes goodLoved :: "'p \<Rightarrow> 'g"
    and excellenceHonored :: "'p \<Rightarrow> 'e"
    and god creature :: "'p"
  assumes "goodLoved god = goodLoved creature"
    "excellenceHonored god \<noteq> excellenceHonored creature"
  shows "\<not> (\<forall> p q. goodLoved p = goodLoved q \<longrightarrow> excellenceHonored p = excellenceHonored q)"
  using assms by blast

end
