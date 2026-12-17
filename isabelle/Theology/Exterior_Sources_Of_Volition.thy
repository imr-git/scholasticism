theory Exterior_Sources_Of_Volition
  imports Intellect_Passion_And_Self_Motion
begin

inductive causal_route :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for leads where
  here: "causal_route leads n n"
| extend: "causal_route leads r k \<Longrightarrow> leads k n \<Longrightarrow> causal_route leads r n"

lemma a_well_founded_series_of_deliberations_has_an_externally_moved_ancestor:
  fixes willed external :: "nat \<Rightarrow> bool" and leads :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes explanation: "\<And>n. willed n \<Longrightarrow> external n \<or> (\<exists>k<n. willed k \<and> leads k n)"
  shows "willed n \<Longrightarrow> \<exists>r. external r \<and> willed r \<and> causal_route leads r n"
proof (induction n rule: less_induct)
  case (less n)
  from explanation[OF less.prems] show ?case
  proof
    assume "external n"
    with less.prems causal_route.here show ?thesis by blast
  next
    assume "\<exists>k<n. willed k \<and> leads k n"
    then obtain k where prior: "k<n" "willed k" "leads k n" by blast
    from less.IH[OF prior(1,2)] obtain r where r: "external r" "willed r" "causal_route leads r k" by blast
    from r(1,2) causal_route.extend[OF r(3) prior(3)] show ?thesis by blast
  qed
qed

lemma an_intrinsic_proximate_source_can_act_under_an_exterior_first_mover:
  fixes first :: "'act"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and selfMoved external proximate :: "'act \<Rightarrow> bool"
  assumes beginning: "(\<forall> x. \<not> prior x first)"
    and mediation: "(\<forall> x. selfMoved x \<longrightarrow> (\<exists> y. prior y x))"
    and alternative: "selfMoved first \<or> external first"
    and interior: "proximate first"
  shows "external first \<and> proximate first \<and> \<not> ((\<forall> x. proximate x \<longrightarrow> \<not> external x))"
proof -
  have first: "external first"
    by (rule first_volition_needs_an_exterior_mover[where prior=prior and selfMoved=selfMoved and externallyMoved=external and firstAct=first, OF beginning mediation alternative])
  with interior show ?thesis by blast
qed

lemma an_exterior_proposal_and_a_voluntary_contribution_exclude_violence_in_the_same_act:
  fixes a :: "'act"
    and presentedOutside contributes wills violent contrary :: "'act \<Rightarrow> bool"
  assumes object: "presentedOutside a"
    and own: "wills a"
    and participation: "(\<forall> x. wills x \<longrightarrow> contributes x)"
    and violence: "(\<forall> x. violent x \<longrightarrow> \<not> contributes x)"
    and opposite: "(\<forall> x. contrary x \<longrightarrow> \<not> wills x)"
  shows "presentedOutside a \<and> \<not> violent a \<and> \<not> contrary a \<and> \<not> ((\<forall> x. presentedOutside x \<longrightarrow> violent x))"
using assms by blast

lemma one_uniform_source_for_varied_acts_need_not_be_a_celestial_body:
  fixes source star :: "'entity"
    and uniform superior body :: "'entity \<Rightarrow> bool"
  assumes one: "uniform source"
    and higher: "superior source"
    and celestial: "body star"
    and limit: "(\<forall> x. body x \<longrightarrow> \<not> superior x)"
  shows "uniform source \<and> source \<noteq> star \<and> \<not> ((\<forall> x. uniform x \<longrightarrow> body x))"
using assms by blast

lemma bodily_disposition_can_affect_an_option_without_directly_moving_immaterial_will:
  fixes star will organ :: "'entity"
    and body immaterial :: "'entity \<Rightarrow> bool"
    and direct presents :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
  assumes heaven: "body star"
    and rational: "immaterial will"
    and bound: "(\<forall> x y. body x \<longrightarrow> direct x y \<longrightarrow> body y)"
    and disjoint: "(\<forall> x. immaterial x \<longrightarrow> \<not> body x)"
    and physical: "direct star organ"
    and sensible: "presents organ will"
  shows "((\<exists> y. direct star y \<and> presents y will)) \<and> \<not> direct star will \<and> organ \<noteq> will"
proof -
  have no: "\<not> direct star will"
    by (rule bodily_causes_cannot_directly_move_will[where body=body and immaterial=immaterial and direct=direct and star=star and will=will, OF heaven rational bound disjoint])
  with physical sensible show ?thesis by blast
qed

lemma correct_predictions_on_two_cases_leave_a_third_agent_free_to_resist:
  fixes follows prediction :: "nat \<Rightarrow> bool"
  assumes similar: "(\<forall> n. prediction n)"
    and first: "follows 0"
    and second: "follows 1"
    and resists: "\<not> follows 2"
  shows "(prediction 0 \<and> follows 0) \<and> (prediction 1 \<and> follows 1) \<and> (prediction 2 \<and> \<not> follows 2) \<and> \<not> ((\<forall> n. prediction n \<longrightarrow> follows n))"
using assms by blast

lemma superiority_and_illumination_do_not_make_an_angel_the_origin_of_the_will:
  fixes god angel :: "'agent"
    and movesWithin causesWill createsSoul illuminates superior :: "'agent \<Rightarrow> bool"
  assumes higher: "superior angel"
    and light: "illuminates angel"
    and distinct: "angel \<noteq> god"
    and intrinsic: "(\<forall> x. movesWithin x \<longrightarrow> causesWill x)"
    and faculty: "(\<forall> x. causesWill x \<longrightarrow> createsSoul x)"
    and creation: "(\<forall> x. createsSoul x \<longrightarrow> x = god)"
  shows "superior angel \<and> illuminates angel \<and> \<not> movesWithin angel \<and> \<not> ((\<forall> x. illuminates x \<longrightarrow> movesWithin x))"
proof -
  have ex: "movesWithin angel \<Longrightarrow> angel = god"
    by (rule creator_alone_moves_will_from_within[where givesVoluntaryMotion=movesWithin and causesWill=causesWill and createsRationalSoul=createsSoul and god=god and mover=angel, OF intrinsic faculty creation])
  with higher light distinct show ?thesis by blast
qed

lemma a_particular_participated_good_cannot_originate_an_inclination_to_universal_good_on_its_own:
  fixes god mover :: "'agent"
    and particular causesUniversal :: "'agent \<Rightarrow> bool"
  assumes participated: "(\<forall> x. x \<noteq> god \<longrightarrow> particular x)"
    and bound: "(\<forall> x. particular x \<longrightarrow> \<not> causesUniversal x)"
    and universal: "causesUniversal mover"
  shows "mover = god \<and> \<not> particular mover"
using assms by blast

lemma motion_toward_good_in_general_does_not_make_every_particular_choice_really_good:
  fixes p :: "'person"
    and g :: "'good"
    and wills suitable apparent :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and real :: "'good \<Rightarrow> bool"
    and generallyMoved :: "'person \<Rightarrow> bool"
    and speciallyMoved :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes choice: "wills p g"
    and mistaken: "\<not> real g"
    and need: "(\<forall> x y. wills x y \<longrightarrow> generallyMoved x)"
    and appetite: "(\<forall> x y. wills x y \<longrightarrow> suitable x y)"
    and judges: "(\<forall> x y. suitable x y \<longrightarrow> apparent x y)"
    and grace: "(\<forall> x y. speciallyMoved x y \<longrightarrow> real y)"
  shows "generallyMoved p \<and> apparent p g \<and> \<not> speciallyMoved p g \<and> \<not> ((\<forall> x y. generallyMoved x \<longrightarrow> wills x y \<longrightarrow> real y))"
proof -
  have pair: "apparent p g \<and> \<not> real g"
    by (rule apparent_good_as_object[where wills=wills and appearsSuitable=suitable and appearsGood=apparent and reallyGood=real and p=p and g=g, OF appetite judges choice mistaken])
  with need choice grace show ?thesis by blast
qed

lemma agreement_on_the_predictions_does_not_identify_the_source_of_a_prediction:
  fixes disposition hidden :: "'account"
    and reportsTrue :: "'account \<Rightarrow> 'forecast \<Rightarrow> bool" and ascribesPrompt :: "'account \<Rightarrow> bool"
  assumes sameReports: "reportsTrue disposition = reportsTrue hidden"
    and naturalCase: "\<not> ascribesPrompt disposition" and alternative: "ascribesPrompt hidden"
  shows "disposition \<noteq> hidden \<and> \<not> (\<exists>identify. \<forall>a. ascribesPrompt a \<longleftrightarrow> identify (reportsTrue a))"
proof -
  have diff: "disposition \<noteq> hidden" using naturalCase alternative by auto
  have no: "\<not> (\<exists>f. \<forall>a. ascribesPrompt a \<longleftrightarrow> f (reportsTrue a))"
  proof
    assume "\<exists>f. \<forall>a. ascribesPrompt a \<longleftrightarrow> f (reportsTrue a)"
    then obtain f where eq: "\<forall>a. ascribesPrompt a \<longleftrightarrow> f (reportsTrue a)" by blast
    from alternative eq have "f (reportsTrue hidden)" by blast
    then have "f (reportsTrue disposition)" using sameReports by simp
    with eq naturalCase show False by blast
  qed
  with diff show ?thesis by blast
qed

end
