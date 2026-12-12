theory Justice_And_Cursing
  imports Justice_And_Derision
begin

lemma predicting_an_evil_and_wishing_it_are_distinct_acts_of_speech:
  fixes foretells wishesHarm :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "foretells warning"
    "\<not> wishesHarm warning"
  shows "\<not> (\<forall> a. foretells a \<longrightarrow> wishesHarm a)"
  using assms by blast

lemma the_biblical_reference_to_a_place_can_concern_what_happened_there:
  fixes siteOf :: "'e \<Rightarrow> 'l"
    and lamented :: "'e \<Rightarrow> bool"
    and associatesWithLament :: "'l \<Rightarrow> bool"
    and event :: "'e"
    and place :: "'l"
  assumes "siteOf event = place"
    "lamented event"
    "\<forall> e. lamented e \<longrightarrow> associatesWithLament (siteOf e)"
  shows "associatesWithLament place"
  using assms by metis

lemma deliberately_willing_anothers_harm_conflicts_with_charitable_goodwill:
  fixes willsHarm seeksNeighborsGood charitable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "willsHarm act"
    "\<forall> a. willsHarm a \<longrightarrow> \<not> seeksNeighborsGood a"
    "\<forall> a. charitable a \<longrightarrow> seeksNeighborsGood a"
  shows "\<not> charitable act"
  using assms by blast

lemma both_the_kind_of_evil_and_the_mode_of_speech_enter_the_comparison:
  fixes sameMode concernsGreaterEvil graverInKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "sameMode first second"
    "concernsGreaterEvil first second"
    "\<forall> a b. sameMode a b \<longrightarrow> concernsGreaterEvil a b \<longrightarrow> graverInKind a b"
  shows "graverInKind first second"
  using assms by blast

end
