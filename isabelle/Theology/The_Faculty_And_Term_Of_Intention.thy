theory The_Faculty_And_Term_Of_Intention
  imports Lombard_Intention_And_Power Moral_Intention
begin

lemma a_rational_presentation_of_an_end_and_the_act_of_tending_to_it_have_distinct_subjects:
  fixes will reason source :: "'faculty"
    and serves :: "'faculty \<Rightarrow> 'faculty \<Rightarrow> bool"
    and principal :: "'faculty \<Rightarrow> bool"
    and presents tends :: "'faculty \<Rightarrow> 'end \<Rightarrow> bool"
    and goal :: "'end"
  assumes powers: "(\<forall> f. f = will \<or> serves f will)"
    and primacy: "(\<forall> f g. principal f \<longrightarrow> \<not> serves f g)"
    and intender: "principal source"
    and moves: "tends source goal"
    and ordered: "presents reason goal"
    and faculties: "reason \<noteq> will"
  shows "source = will \<and> tends will goal \<and> presents reason goal \<and> source \<noteq> reason"
proof -
  have s: "source = will" by (rule intention_belongs_to_directing_will[where serves=serves and principallyIntends=principal and faculty=source and will=will, OF powers primacy intender])
  with moves ordered faculties show ?thesis by auto
qed

lemma the_light_of_the_agents_intention_does_not_determine_what_the_work_will_bring_about:
  fixes first second :: "'case"
    and aim :: "'case \<Rightarrow> 'end"
    and result :: "'case \<Rightarrow> 'outcome"
    and attribution :: "'end \<Rightarrow> 'outcome"
  assumes knownAim: "aim first = aim second"
    and uncertain: "result first \<noteq> result second"
  shows "\<not> (attribution (aim first) = result first \<and> attribution (aim second) = result second)"
using assms by metis

lemma the_wills_attention_can_join_perception_and_memory_to_distinct_objects:
  fixes sight thought :: "'act"
    and seen remembered :: "'object"
    and will :: "'faculty"
    and attendsTo :: "'act \<Rightarrow> 'object"
    and director :: "'act \<Rightarrow> 'faculty"
  assumes external: "attendsTo sight = seen"
    and internal: "attendsTo thought = remembered"
    and different: "seen \<noteq> remembered"
    and attention: "director sight = will \<and> director thought = will"
  shows "sight \<noteq> thought \<and> director sight = director thought \<and> \<not> ((\<forall> x y. director x = director y \<longrightarrow> attendsTo x = attendsTo y))"
using assms by metis

lemma health_willed_absolutely_as_a_terminus_and_in_repose_gives_three_descriptions_of_an_end:
  fixes wish treatment :: "'act"
    and health :: "'end"
    and wants rests intends :: "'act \<Rightarrow> 'end \<Rightarrow> bool"
    and route :: "'act \<Rightarrow> 'means \<Rightarrow> 'end \<Rightarrow> bool"
    and medicine :: "'means"
  assumes desire: "wants wish health"
    and bare: "\<not> ((\<exists> m. route wish m health))"
    and through: "route treatment medicine health"
    and directed: "(\<forall> a g. intends a g \<longleftrightarrow> wants a g \<and> ((\<exists> m. route a m g)))"
    and aim: "wants treatment health"
    and unfulfilled: "\<not> rests treatment health"
  shows "(wants wish health \<and> \<not> intends wish health) \<and> (intends treatment health \<and> \<not> rests treatment health)"
using assms by blast

lemma the_end_of_one_leg_of_a_journey_need_not_be_a_place_of_final_repose:
  fixes a b c :: "'goal"
    and leg :: "'goal \<Rightarrow> 'goal \<Rightarrow> bool"
    and intendable restsFinally properFruition :: "'goal \<Rightarrow> bool"
  assumes ab: "leg a b"
    and bc: "leg b c"
    and endOfLeg: "(\<forall> x y. leg x y \<longrightarrow> intendable y)"
    and distinct: "b \<noteq> c"
    and finalRest: "(\<forall> x. restsFinally x \<longleftrightarrow> x = c)"
    and enjoyment: "(\<forall> x. properFruition x \<longrightarrow> restsFinally x)"
  shows "(intendable b \<and> \<not> properFruition b) \<and> (intendable c \<and> restsFinally c) \<and> \<not> ((\<forall> x. intendable x \<longrightarrow> x = c))"
proof -
  have both: "intendable b \<and> intendable c \<and> b \<noteq> c" by (rule intermediate_end_can_be_intended[where start=a and middle=b and finish=c and leg=leg, OF ab bc endOfLeg distinct])
  with finalRest enjoyment show ?thesis by blast
qed

lemma a_common_final_happiness_leaves_distinct_proximate_objects_of_intention:
  fixes first second :: "'act"
    and proximate :: "'act \<Rightarrow> 'end"
    and ultimate :: "'end \<Rightarrow> 'end"
    and beatitude :: "'end"
  assumes distinct: "proximate first \<noteq> proximate second"
    and one: "ultimate (proximate first) = beatitude"
    and two: "ultimate (proximate second) = beatitude"
  shows "((\<exists> x y. x \<noteq> y \<and> ultimate x = ultimate y)) \<and> \<not> ((\<forall> a. proximate a = beatitude))"
proof -
  have d: "proximate first \<noteq> proximate second \<and> ultimate (proximate first) = ultimate (proximate second)" by (rule distinct_proximate_ends_can_share_one_ultimate_end[where first=first and second=second and proximate=proximate and ultimate=ultimate and beatitude=beatitude, OF distinct one two])
  then show ?thesis by metis
qed

lemma knowing_every_intention_and_being_addressed_in_prayer_leave_other_immediate_objects_possible:
  fixes god other :: "'object"
    and prayer journey :: "'act"
    and objectOf :: "'act \<Rightarrow> 'object"
    and knows :: "'object \<Rightarrow> 'act \<Rightarrow> bool"
    and prays :: "'act \<Rightarrow> bool"
  assumes omniscient: "(\<forall> a. knows god a)"
    and cry: "prays prayer"
    and addressed: "(\<forall> a. prays a \<longrightarrow> objectOf a = god)"
    and travels: "objectOf journey = other"
    and different: "other \<noteq> god"
  shows "(knows god journey \<and> objectOf prayer = god) \<and> \<not> prays journey \<and> \<not> ((\<forall> a. objectOf a = god))"
using assms by metis

end
