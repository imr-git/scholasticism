theory Aquinas_Baptismal_Causality
  imports Main
begin

text \<open>ST I-II, q. 112, a. 1. The power in question is the agent's own
  natural power to produce the effect of grace.\<close>

theorem principal_cause_of_grace_is_god:
  fixes god :: "'agent" and created within_own_power principal :: "'agent \<Rightarrow> bool"
  assumes creator_or_creature: "\<And>a. a = god \<or> created a"
    and principal_power: "\<And>a. principal a \<Longrightarrow> within_own_power a"
    and grace_exceeds_nature: "\<And>a. created a \<Longrightarrow> \<not> within_own_power a"
    and "principal a"
  shows "a = god"
  using assms by blast

text \<open>ST III, q. 62, a. 1. Causal predicates concern the same effect of grace.\<close>

theorem baptism_is_an_instrument:
  fixes god washing :: 'agent
    and acts_through :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and efficient principal instrumental :: "'agent \<Rightarrow> bool"
  assumes titus_3_5: "saved_through_washing"
    and aquinas_reading: "saved_through_washing \<Longrightarrow> acts_through god washing"
    and operation: "\<And>a i. acts_through a i \<Longrightarrow> efficient i"
    and causal_division: "\<And>i. efficient i \<Longrightarrow> principal i \<or> instrumental i"
    and principal_grace: "\<And>i. principal i \<Longrightarrow> i = god"
    and created_washing: "washing \<noteq> god"
  shows "instrumental washing \<and> \<not> principal washing"
  using assms by blast

theorem baptismal_efficacy_from_created_power:
  fixes god washing :: 'agent
    and created within_own_power efficient principal instrumental :: "'agent \<Rightarrow> bool"
    and acts_through :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes division: "\<And>a. a = god \<or> created a"
    and own_power: "\<And>a. principal a \<Longrightarrow> within_own_power a"
    and exceeds: "\<And>a. created a \<Longrightarrow> \<not> within_own_power a"
    and titus: "saved_through_washing"
    and reading: "saved_through_washing \<Longrightarrow> acts_through god washing"
    and operation: "\<And>a i. acts_through a i \<Longrightarrow> efficient i"
    and modes: "\<And>i. efficient i \<Longrightarrow> principal i \<or> instrumental i"
    and distinction: "washing \<noteq> god"
  shows "efficient washing \<and> instrumental washing \<and> \<not> principal washing"
proof -
  have only_god: "\<And>a. principal a \<Longrightarrow> a = god"
    by (rule principal_cause_of_grace_is_god[where created=created and within_own_power=within_own_power and principal=principal])
       (use division own_power exceeds in auto)
  have mode: "instrumental washing \<and> \<not> principal washing"
    by (rule baptism_is_an_instrument[where god=god and efficient=efficient and acts_through=acts_through
          and saved_through_washing=saved_through_washing])
       (use titus reading operation modes only_god distinction in auto)
  with titus reading operation show ?thesis by blast
qed

theorem accompanying_sign_can_lack_efficacy:
  "\<exists>(sign_occurs :: unit \<Rightarrow> bool) (grace_given :: unit \<Rightarrow> bool)
    (acts_through :: bool \<Rightarrow> bool \<Rightarrow> bool) efficient principal instrumental.
     sign_occurs () \<and> grace_given () \<and> (\<forall>e. sign_occurs e \<longrightarrow> grace_given e) \<and>
     principal False \<and> (\<forall>a i. acts_through a i \<longrightarrow> efficient i) \<and>
     (\<forall>i. efficient i \<longrightarrow> principal i \<or> instrumental i) \<and>
     (\<forall>i. principal i \<longrightarrow> i = False) \<and>
     True \<noteq> False \<and> \<not> acts_through False True \<and> \<not> instrumental True"
  apply (rule exI[of _ "\<lambda>_. True"])+
  apply (rule exI[of _ "\<lambda>_ _. False"])
  apply (rule exI[of _ "\<lambda>i. i = False"])
  apply (rule exI[of _ "\<lambda>i. i = False"])
  apply (rule exI[of _ "\<lambda>_. False"])
  by simp

end
