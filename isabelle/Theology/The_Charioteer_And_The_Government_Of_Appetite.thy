theory The_Charioteer_And_The_Government_Of_Appetite
  imports Moral_Virtue_Subjects Intellect_Passion_And_Self_Motion
begin

lemma sharing_a_sensory_power_does_not_settle_its_capacity_to_participate_in_reason:
  fixes senses responsive :: "'p \<Rightarrow> bool"
  assumes common: "senses human \<and> senses animal" and participates: "responsive human" and lack: "\<not> responsive animal"
  shows "(senses human \<and> responsive human) \<and> human \<noteq> animal \<and>
    \<not> (\<forall>p. senses p \<longrightarrow> \<not> responsive p) \<and> \<not> (\<forall>p. senses p \<longrightarrow> responsive p)"
  using common participates lack by blast

lemma a_bodily_member_can_serve_justice_without_being_the_source_of_its_goodness:
  fixes offered serving goodOfItself :: "'m \<Rightarrow> bool"
  assumes oblation: "offered limb" and use: "\<forall>m. offered m \<longrightarrow> serving m" and lack: "\<not> goodOfItself limb"
  shows "serving limb \<and> \<not> (\<forall>m. serving m \<longrightarrow> goodOfItself m)"
  using oblation use lack by blast

lemma an_ill_disposed_instrument_can_prevent_a_perfect_act_even_under_a_well_disposed_director:
  fixes perfect :: "'a \<Rightarrow> bool" and directs serves :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and disposed :: "'p \<Rightarrow> bool"
  assumes guide: "directs reason a" and instrument: "serves appetite a"
    and agent: "\<forall>x p. perfect x \<longrightarrow> directs p x \<longrightarrow> disposed p" and tool: "\<forall>x p. perfect x \<longrightarrow> serves p x \<longrightarrow> disposed p"
  shows "(perfect a \<longrightarrow> disposed reason \<and> disposed appetite) \<and>
    ((disposed reason \<and> \<not> disposed appetite) \<longrightarrow> \<not> perfect a) \<and> (\<not> disposed reason \<longrightarrow> \<not> perfect a)"
proof -
  have joint: "perfect a \<Longrightarrow> disposed reason \<and> disposed appetite"
    by (rule sensitive_power_must_share_in_rational_order[where perfect=perfect and directs=directs and serves=serves and disposed=disposed and reason=reason and appetite=appetite and a=a, OF _ guide instrument agent tool])
  then show ?thesis by blast
qed

lemma an_appetite_that_can_resist_and_also_obey_needs_a_different_kind_of_government:
  fixes commands follows resists influences bodily :: "'t \<Rightarrow> bool"
  assumes both: "commands opposed \<and> commands obedient" and obeys: "follows obedient"
    and against: "resists opposed" and opposition: "\<forall>t. resists t \<longrightarrow> \<not> follows t"
    and pressure: "influences opposed" and naturalMovement: "\<forall>t. commands t \<longrightarrow> bodily t"
  shows "(bodily opposed \<and> \<not> follows opposed) \<and> (bodily obedient \<and> follows obedient) \<and>
    opposed \<noteq> obedient \<and> \<not> (\<forall>t. commands t \<longrightarrow> follows t)"
proof -
  have two: "commands opposed \<and> influences opposed \<and> opposed \<noteq> obedient \<and> \<not> (\<forall>t. commands t \<longrightarrow> follows t)"
    by (rule political_rule_allows_a_contrary_movement_in_what_is_governed[where resisted=opposed and followed=obedient and commands=commands and complies=follows and resists=resists and influences=influences, OF both obeys against opposition pressure])
  show ?thesis using two naturalMovement both opposition against obeys by blast
qed

datatype seat_kind = Irascible | Concupiscible | Reason
datatype habit_kind = Courage | Temperance | Prudence
fun seat_of :: "habit_kind \<Rightarrow> seat_kind" where
  "seat_of Courage = Irascible" | "seat_of Temperance = Concupiscible" | "seat_of Prudence = Reason"

lemma courage_and_temperance_can_contribute_to_choice_from_seats_distinct_from_prudence:
  "seat_of Courage = Irascible \<and> seat_of Temperance = Concupiscible \<and>
   seat_of Courage \<noteq> seat_of Prudence \<and> seat_of Temperance \<noteq> seat_of Prudence \<and>
   (\<forall>x. seat_of x = seat_of Prudence \<longrightarrow> x = Prudence)"
  by (auto; case_tac x; simp)

lemma directing_passion_toward_the_right_end_leaves_the_selection_of_a_suitable_means_open:
  fixes soundChoice :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  defines sc: "soundChoice \<equiv> (\<lambda>e m. e = True \<and> m = True)"
  shows "soundChoice True True \<and> \<not> soundChoice True False \<and> \<not> soundChoice False True \<and>
    (\<forall>e m. soundChoice e m \<longrightarrow> e = True \<and> m = True)"
  unfolding sc by simp

end
