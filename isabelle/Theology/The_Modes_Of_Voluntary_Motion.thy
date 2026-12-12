theory The_Modes_Of_Voluntary_Motion
  imports Moral_Necessity Intellect_Passion_And_Self_Motion
begin

lemma the_natural_scope_of_willing_includes_goods_of_faculty_and_substance:
  fixes truth life :: "'good"
    and fitsIntellect fitsSubstance fitsNature naturallyWilled :: "'good \<Rightarrow> bool"
  assumes knowing: "fitsintellect truth"
    and living: "fitsSubstance life"
    and distinct: "\<not> fitsintellect life"
    and faculty: "(\<forall> x. fitsintellect x \<longrightarrow> fitsnature x)"
    and being: "(\<forall> x. fitsSubstance x \<longrightarrow> fitsnature x)"
    and inclination: "(\<forall> x. fitsnature x \<longrightarrow> naturallyWilled x)"
  shows "truth \<noteq> life \<and> naturallyWilled truth \<and> naturallyWilled life \<and> \<not> ((\<forall> x. naturallyWilled x \<longrightarrow> fitsintellect x))"
proof -
  have h: "naturallyWilled truth \<and> naturallyWilled life" by (rule natural_inclination_to_truth_and_life[OF knowing living faculty being inclination])
  from h knowing distinct show ?thesis by blast
qed

lemma one_form_can_persist_while_the_motion_that_follows_it_occurs_only_in_some_conditions:
  fixes atPlace away :: "'state"
    and hot displaced rises :: "'state \<Rightarrow> bool"
  assumes form: "(\<forall> s. hot s)"
    and rest: "\<not> displaced atPlace"
    and out: "displaced away"
    and naturalMotion: "(\<forall> s. rises s \<longleftrightarrow> displaced s)"
  shows "atPlace \<noteq> away \<and> (hot atPlace \<and> hot away) \<and> rises away \<and> \<not> rises atPlace \<and> \<not> ((\<forall> s. hot s \<longrightarrow> rises s))"
using assms by blast

lemma one_general_formal_object_can_admit_contrary_particular_choices:
  fixes left right :: "'option"
    and here there :: "'state"
    and chosen :: "'state \<Rightarrow> 'option"
    and good :: "'option \<Rightarrow> bool"
  assumes one: "chosen here = left"
    and two: "chosen there = right"
    and apart: "left \<noteq> right"
    and range: "(\<forall> s. good (chosen s))"
  shows "good left \<and> good right \<and> here \<noteq> there \<and> \<not> ((\<exists> x. (\<forall> s. chosen s = x)))"
using assms by metis

lemma a_good_which_specifies_every_actual_choice_under_a_description_need_not_be_attended_to_at_every_time:
  fixes perfect :: "'good"
    and considers wills :: "'state \<Rightarrow> 'good \<Rightarrow> bool"
    and exercises :: "'state \<Rightarrow> bool"
  assumes aversion: "(\<exists> s. \<not> considers s perfect)"
    and attention: "(\<forall> s x. wills s x \<longrightarrow> considers s x)"
    and specifies: "(\<forall> s. exercises s \<longrightarrow> wills s perfect)"
  shows "((\<forall> s. exercises s \<longrightarrow> wills s perfect)) \<and> ((\<exists> s. \<not> wills s perfect \<and> \<not> exercises s)) \<and> \<not> ((\<forall> s. wills s perfect))"
proof -
  have e: "\<exists>s. \<not> wills s perfect" by (rule an_object_does_not_necessitate_exercise[OF aversion attention])
  from e specifies show ?thesis by blast
qed

lemma good_under_one_consideration_can_fail_under_another_just_as_a_contingent_claim_can_change_truth_value:
  fixes favorable defective :: "'aspect"
    and first second :: "'state"
    and perfect particular :: "'aspect \<Rightarrow> bool"
    and necessary contingent :: "'state \<Rightarrow> bool"
  assumes whole: "(\<forall> x. perfect x)"
    and yes: "particular favorable"
    and no: "\<not> particular defective"
    and always: "(\<forall> s. necessary s)"
    and thenTrue: "contingent first"
    and thenFalse: "\<not> contingent second"
  shows "favorable \<noteq> defective \<and> first \<noteq> second \<and> ((\<forall> a. perfect a)) \<and> \<not> ((\<forall> a. particular a)) \<and> ((\<forall> s. necessary s)) \<and> \<not> ((\<forall> s. contingent s))"
using assms by blast

lemma wanting_an_end_extends_to_an_indispensable_condition_but_need_not_extend_to_every_possible_means:
  fixes plan :: "'plan"
    and ends lives usesOptional :: "'plan \<Rightarrow> bool"
  assumes realized: "ends plan"
    and life: "(\<forall> p. ends p \<longrightarrow> lives p)"
    and alternative: "\<not> usesOptional plan"
  shows "lives plan \<and> \<not> ((\<forall> p. ends p \<longrightarrow> usesOptional p)) \<and> \<not> ((\<forall> p. lives p \<longrightarrow> usesOptional p))"
using assms by blast

lemma an_impulse_can_arise_without_consent_and_consent_can_be_withheld_before_the_impulse_abates:
  fixes resists complies :: "'state"
    and impulse consent rational :: "'state \<Rightarrow> bool"
  assumes arises: "impulse resists"
    and endures: "impulse complies"
    and free: "rational resists"
    and refusal: "\<not> consent resists"
    and submission: "consent complies"
  shows "resists \<noteq> complies \<and> impulse complies \<and> (impulse resists \<and> rational resists \<and> \<not> consent resists) \<and> \<not> ((\<forall> s. impulse s \<longrightarrow> consent s)) \<and> \<not> ((\<forall> s. \<not> consent s \<longrightarrow> \<not> impulse s))"
using assms by blast

lemma the_absence_of_rational_choice_and_choice_with_capacity_to_resist_exhaust_the_two_cases:
  fixes s :: "'state"
    and bound free voluntary canResist :: "'state \<Rightarrow> bool"
  assumes division: "bound s \<or> free s"
    and eclipse: "(\<forall> x. bound x \<longrightarrow> \<not> voluntary x)"
    and discretion: "(\<forall> x. free x \<longrightarrow> canResist x)"
  shows "(\<not> voluntary s \<or> canResist s) \<and> \<not> (voluntary s \<and> \<not> canResist s)"
proof -
  have h: "voluntary s \<Longrightarrow> canResist s" by (rule passion_does_not_necessitate_an_act_of_will[OF division eclipse discretion])
  from h show ?thesis by blast
qed

lemma a_reasoned_choice_of_a_particular_good_can_take_place_without_a_concurring_passion:
  fixes act :: "'action"
    and particular perceived chosen passionSupports :: "'action \<Rightarrow> bool"
  assumes object: "particular act"
    and appraisal: "perceived act"
    and decision: "chosen act"
    and without: "\<not> passionSupports act"
  shows "((\<exists> x. particular x \<and> perceived x \<and> chosen x)) \<and> \<not> ((\<forall> x. particular x \<longrightarrow> chosen x \<longrightarrow> passionSupports x))"
using assms by blast

lemma efficacy_in_every_possible_order_does_not_make_one_particular_choice_necessary_in_all_orders:
  fixes actual alternate :: "'order"
    and moved wills :: "'order \<Rightarrow> bool"
  assumes current: "moved actual"
    and efficacy: "(\<forall> w. moved w \<longrightarrow> wills w)"
    and possibleOtherwise: "\<not> wills alternate"
  shows "((\<forall> w. \<not> (moved w \<and> \<not> wills w))) \<and> wills actual \<and> \<not> moved alternate \<and> actual \<noteq> alternate \<and> \<not> ((\<forall> w. wills w))"
using assms by blast

lemma an_effect_produced_by_god_can_exceed_the_created_subjects_natural_power:
  fixes rise ordinary :: "'effect"
    and divinelyDone natural :: "'effect \<Rightarrow> bool"
  assumes resurrection: "divinelyDone rise"
    and above: "\<not> natural rise"
    and normal: "natural ordinary"
    and providence: "divinelyDone ordinary"
  shows "rise \<noteq> ordinary \<and> (divinelyDone rise \<and> divinelyDone ordinary) \<and> \<not> ((\<forall> e. divinelyDone e \<longrightarrow> natural e))"
using assms by blast

lemma providential_direction_can_preserve_the_distinct_modes_of_a_contingent_and_a_necessary_cause:
  fixes will :: "'cause"
    and deed other :: "'act"
    and openCause :: "'cause \<Rightarrow> bool"
    and governs produces :: "'cause \<Rightarrow> 'act \<Rightarrow> bool"
    and contingent necessary :: "'act \<Rightarrow> bool"
  assumes options: "openCause will"
    and moved: "governs will deed"
    and action: "produces will deed"
    and preserves: "(\<forall> c a. openCause c \<longrightarrow> governs c a \<longrightarrow> produces c a \<longrightarrow> contingent a)"
    and modes: "(\<forall> a. contingent a \<longrightarrow> \<not> necessary a)"
    and otherMode: "necessary other"
  shows "contingent deed \<and> deed \<noteq> other \<and> \<not> ((\<forall> a. contingent a \<or> necessary a \<longrightarrow> necessary a))"
proof -
  have h: "contingent deed \<and> \<not> necessary deed" by (rule providence_preserves_contingent_agency[OF options moved action preserves modes])
  from h otherMode show ?thesis by blast
qed

lemma willing_every_recognized_necessary_condition_does_not_force_choice_of_an_optional_means:
  fixes witness :: "'plan"
    and life optional :: "'means"
    and achieves :: "'plan \<Rightarrow> bool"
    and uses :: "'plan \<Rightarrow> 'means \<Rightarrow> bool"
    and wills :: "'means \<Rightarrow> bool"
  assumes possible: "achieves witness"
    and without: "\<not> uses witness optional"
    and requiredLife: "(\<forall> p. achieves p \<longrightarrow> uses p life)"
    and assent: "(\<forall> m. ((\<forall> p. achieves p \<longrightarrow> uses p m)) \<longrightarrow> wills m)"
  shows "wills life \<and> life \<noteq> optional \<and> \<not> ((\<forall> p. achieves p \<longrightarrow> uses p optional)) \<and> ((\<exists> accepts. ((\<forall> m. ((\<forall> p. achieves p \<longrightarrow> uses p m)) \<longrightarrow> accepts m)) \<and> \<not> accepts optional))"
proof -
  have no: "\<not> (\<forall>p. achieves p \<longrightarrow> uses p optional)" using possible without by blast
  have exists: "\<exists>accepts. (\<forall>m. (\<forall>p. achieves p \<longrightarrow> uses p m) \<longrightarrow> accepts m) \<and> \<not> accepts optional"
    by (rule exI[where x="\<lambda>m. \<forall>p. achieves p \<longrightarrow> uses p m"], use no in simp)
  with possible without requiredLife assent no show ?thesis by metis
qed

lemma the_conditional_efficacy_of_divine_motion_admits_a_two_order_countermodel:
  shows "\<exists>moved wills :: bool \<Rightarrow> bool. (\<forall>w. \<not> (moved w \<and> \<not> wills w)) \<and> (moved True \<and> wills True) \<and> (\<not> moved False \<and> \<not> wills False) \<and> \<not> (\<forall>w. wills w)"
proof -
  let ?a = "\<lambda>w::bool. w = True"
  have inside: "?a True" and outside: "\<not> ?a False" by simp_all
  have conditional: "\<forall>w. ?a w \<longrightarrow> ?a w" by simp
  have h: "(\<forall>w. \<not> (?a w \<and> \<not> ?a w)) \<and> ?a True \<and> \<not> ?a False \<and> True \<noteq> False \<and> \<not> (\<forall> w. ?a w)"
    by (rule efficacy_in_every_possible_order_does_not_make_one_particular_choice_necessary_in_all_orders[where actual=True and alternate=False and moved="?a" and wills="?a", OF inside conditional outside])
  show ?thesis
  proof (intro exI[where x="?a"])
    have restricted: "\<forall>w. \<not> (?a w \<and> \<not> ?a w)" by (rule h[THEN conjunct1])
    have possible: "\<not> (\<forall>w. ?a w)" by (rule h[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
    show "(\<forall>w. \<not> (?a w \<and> \<not> ?a w)) \<and> (?a True \<and> ?a True) \<and> (\<not> ?a False \<and> \<not> ?a False) \<and> \<not> (\<forall>w. ?a w)" by (rule conjI[OF restricted conjI[OF conjI[OF inside inside] conjI[OF conjI[OF outside outside] possible]]])
  qed
qed

lemma a_passions_change_in_appraisal_can_coexist_with_a_stable_contrary_rational_judgment:
  fixes anger calm :: "'state"
    and option :: "'good"
    and suitable movesAsObject approves :: "'state \<Rightarrow> 'good \<Rightarrow> bool"
  assumes disposition: "suitable anger option \<and> \<not> suitable calm option"
    and presentation: "(\<forall> s g. movesAsObject s g \<longleftrightarrow> suitable s g)"
    and rationalVerdict: "\<not> approves anger option"
    and stable: "approves anger option \<longleftrightarrow> approves calm option"
  shows "(movesAsObject anger option \<and> \<not> approves anger option) \<and> (\<not> movesAsObject calm option \<and> \<not> approves calm option) \<and> \<not> ((\<forall> s g. movesAsObject s g \<longleftrightarrow> approves s g))"
proof -
  have core: "anger \<noteq> calm \<and> movesAsObject anger option \<and> \<not> movesAsObject calm option \<and> \<not> (\<exists>byItem. \<forall>s g. movesAsObject s g \<longleftrightarrow> byItem g)"
    by (rule one_sensible_option_can_win_approval_in_anger_and_lose_it_in_calm[where anger=anger and calm=calm and option=option and suitable=suitable and movesAsObject=movesAsObject, OF disposition presentation])
  from core rationalVerdict stable show ?thesis by blast
qed

end
