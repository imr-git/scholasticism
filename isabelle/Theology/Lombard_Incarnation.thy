theory Lombard_Incarnation
  imports Lombard_Creative_Goodness
begin

lemma fittingness_of_preserving_one_filial_subject:
  fixes son father :: "'person"
    and eternallyFilial fitting canAssume :: "'person \<Rightarrow> bool"
  assumes onlySon: "\<forall>p. eternallyFilial p \<longrightarrow> p = son"
    and sameBearer: "\<forall>p. fitting p \<longrightarrow> eternallyFilial p"
    and distinction: "father \<noteq> son"
    and capacity: "canAssume father"
  shows "(\<forall>p. fitting p \<longrightarrow> p = son) \<and> canAssume father \<and> \<not> fitting father"
  using assms by metis

lemma whole_human_healing_requires_flesh_and_soul:
  fixes flesh soul :: "'constituent"
    and humanPart healed assumed :: "'constituent \<Rightarrow> bool"
  assumes body: "humanPart flesh"
    and mind: "humanPart soul"
    and whole: "\<forall>c. humanPart c \<longrightarrow> healed c"
    and remedy: "\<forall>c. healed c \<longrightarrow> assumed c"
  shows "assumed flesh \<and> assumed soul"
  using assms by metis

lemma conception_leaves_no_unassumed_flesh_interval:
  fixes conceived united :: "'time \<Rightarrow> bool"
    and conception union :: "'time"
    and atOrAfter :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes conceptionTime: "\<forall>t. conceived t \<longrightarrow> atOrAfter t conception"
    and sameBeginning: "conception = union"
    and assumption: "\<forall>t. atOrAfter t union \<longrightarrow> united t"
  shows "\<not> (\<exists>t. conceived t \<and> \<not> united t)"
  using assms by metis

lemma material_descent_does_not_make_christ_tithed_in_abraham:
  fixes christ :: "'person"
    and lineage seminallyIncluded tithed :: "'person \<Rightarrow> bool"
  assumes flesh: "lineage christ"
    and exception: "\<not> seminallyIncluded christ"
    and levitical: "\<forall>p. tithed p \<longrightarrow> seminallyIncluded p"
  shows "lineage christ \<and> \<not> tithed christ"
  using assms by metis

lemma efficient_agency_in_conception_does_not_make_a_father:
  fixes spirit father :: "'person"
    and actsInConception fatherOfSon :: "'person \<Rightarrow> bool"
  assumes agency: "actsInConception spirit"
    and onlyFather: "\<forall>p. fatherOfSon p \<longrightarrow> p = father"
    and distinct: "spirit \<noteq> father"
  shows "actsInConception spirit \<and> \<not> (\<forall>p. actsInConception p \<longrightarrow> fatherOfSon p)"
  using assms by metis

lemma assumption_excludes_an_antecedent_independent_person:
  fixes assumedAsPrior subsistedApartBefore :: "'person \<Rightarrow> bool"
    and humanityAssumed :: "bool"
  assumes natureTaken: "humanityAssumed"
    and personReading: "\<forall>p. assumedAsPrior p \<longrightarrow> subsistedApartBefore p"
    and simultaneous: "\<forall>p. \<not> subsistedApartBefore p"
  shows "humanityAssumed \<and> \<not> (\<exists>p. assumedAsPrior p)"
  using assms by metis

lemma one_person_does_not_adjudicate_the_three_accounts:
  fixes compositeView clothingView :: "'account"
    and onePerson compositePerson :: "'account \<Rightarrow> bool"
  assumes commonSecond: "onePerson compositeView"
    and commonThird: "onePerson clothingView"
    and second: "compositePerson compositeView"
    and third: "\<not> compositePerson clothingView"
  shows "\<not> (\<forall>a. onePerson a \<longrightarrow> compositePerson a) \<and> \<not> (\<forall>a. onePerson a \<longrightarrow> \<not> compositePerson a)"
  using assms by metis

lemma appointment_as_man_does_not_begin_divine_sonship:
  fixes isSon :: "'time \<Rightarrow> bool"
    and beginsSonship predestinedAsHuman :: "bool"
  assumes eternal: "\<forall>t. isSon t"
    and newStatus: "beginsSonship \<longrightarrow> (\<exists>t. \<not> isSon t)"
    and humanity: "predestinedAsHuman"
  shows "predestinedAsHuman \<and> \<not> beginsSonship"
  using assms by metis

lemma two_nativities_have_one_personal_subject:
  fixes eternal temporal :: "'birth"
    and father virgin son :: "'person"
    and source bearer :: "'birth \<Rightarrow> 'person"
  assumes divineBirth: "source eternal = father"
    and humanBirth: "source temporal = virgin"
    and different: "father \<noteq> virgin"
    and first: "bearer eternal = son"
    and second: "bearer temporal = son"
  shows "eternal \<noteq> temporal \<and> bearer eternal = bearer temporal"
  using assms by metis

lemma worship_of_the_incarnate_word_has_a_divine_recipient:
  fixes word :: "'person"
    and worship :: "'act"
    and recipient :: "'act \<Rightarrow> 'person"
    and creator solelyCreated :: "'person \<Rightarrow> bool"
  assumes directed: "recipient worship = word"
    and deity: "creator word"
    and distinction: "\<forall>p. creator p \<longrightarrow> \<not> solelyCreated p"
  shows "creator (recipient worship) \<and> \<not> solelyCreated (recipient worship)"
  using assms by metis

lemma grace_of_union_does_not_make_the_son_adoptive:
  fixes word :: "'person"
    and naturalSon adopted gracedUnion :: "'person \<Rightarrow> bool"
  assumes eternal: "naturalSon word"
    and union: "gracedUnion word"
    and adoption: "\<forall>p. adopted p \<longrightarrow> \<not> naturalSon p"
  shows "gracedUnion word \<and> \<not> adopted word"
  using assms by metis

end
