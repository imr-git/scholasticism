theory Aquinas_Manifestation_And_Acquired_Wisdom
  imports Human_Knowledge Lombard_Fullness_And_Scope_Of_Wisdom_Arguments
begin

lemma later_disclosure_and_new_abstraction_can_concern_an_object_already_known_by_infusion:
  fixes early later :: "'time" and object :: "'object"
    and acquired infused disclosed :: "'time \<Rightarrow> 'object \<Rightarrow> bool"
    and firstInfusedLater potential understood :: "'object \<Rightarrow> bool"
    and abstracts :: "'agent \<Rightarrow> 'object \<Rightarrow> bool" and agentPower :: "'agent \<Rightarrow> bool"
    and hearersGain movedToPraise :: "'time \<Rightarrow> bool"
  assumes fullInfusion: "\<forall>t x. infused t x"
    and newInfusion: "\<forall>x. firstInfusedLater x \<longrightarrow> \<not> infused early x"
    and earlierSilence: "\<not> disclosed early object" and laterTeaching: "disclosed later object"
    and fruit: "\<forall>t. disclosed t object \<longrightarrow> hearersGain t" and praise: "\<forall>t. hearersGain t \<longrightarrow> movedToPraise t"
    and retained: "\<forall>x. acquired early x \<longrightarrow> acquired later x" and novel: "\<not> acquired early object"
    and sensible: "potential object" and laterUnderstanding: "understood object"
    and actualization: "\<forall>x. potential x \<longrightarrow> understood x \<longrightarrow> (\<exists>a. abstracts a x)"
    and operation: "\<forall>a x. abstracts a x \<longrightarrow> agentPower a" and reception: "\<forall>a x. abstracts a x \<longrightarrow> acquired later x"
  shows "(\<exists>a. agentPower a \<and> abstracts a object) \<and>
    ((\<forall>x. acquired early x \<longrightarrow> acquired later x) \<and> \<not> acquired early object \<and> acquired later object) \<and>
    (infused early object \<and> infused later object \<and> \<not> firstInfusedLater object) \<and>
    (\<not> disclosed early object \<and> disclosed later object \<and> hearersGain later \<and> movedToPraise later) \<and>
    \<not> (\<forall>x. acquired later x \<longrightarrow> \<not> acquired early x \<longrightarrow> \<not> infused early x)"
proof -
  have receives: "\<exists>a. agentPower a \<and> abstracts a object \<and> acquired later object"
    by (rule abstraction_supplies_an_acquired_intelligible[where image=object and potential=potential
       and understood=understood and received="acquired later" and abstracts=abstracts and agent_power=agentPower];
       use sensible laterUnderstanding actualization operation reception in blast)
  have initially: "infused early object" and subsequently: "infused later object"
    using fullInfusion by blast+
  have disclosure: "(disclosed later object \<and> \<not> firstInfusedLater object) \<and>
      (\<not> disclosed early object \<and> disclosed later object) \<and> (hearersGain later \<and> movedToPraise later)"
    by (rule the_later_disclosure_of_wisdom_can_enrich_the_hearers_and_move_them_to_praise_without_first_enriching_the_teacher
        [where wisdom=object and early=early and later=later and presentAtConception="infused early"
         and shownLater="disclosed later" and firstAcquiredLater=firstInfusedLater
         and disclosedToHearers="\<lambda>t. disclosed t object" and gainByHearing=hearersGain
         and movedToPraise=movedToPraise, OF initially laterTeaching newInfusion earlierSilence laterTeaching fruit praise])
  show ?thesis using receives initially subsequently retained novel disclosure by blast
qed

end
