theory Common_Use_Commerce_And_The_Debts_Of_Neighbors
  imports The_Choice_Of_Officers_And_The_Limits_Of_Royal_Power
begin

lemma the_permission_to_eat_from_a_neighbors_vineyard_would_threaten_peace_if_every_use_of_anothers_property_were_an_injury:
  fixes meal :: "'a"
    and usesAnotherHolding allowed injures peaceful :: "'a \<Rightarrow> bool"
  assumes "usesAnotherHolding meal \<and> allowed meal"
    "\<forall> a. usesAnotherHolding a \<longrightarrow> injures a"
    "\<forall> a. injures a \<longrightarrow> \<not> peaceful a"
  shows "allowed meal \<and> \<not> peaceful meal"
  using assms by blast

lemma permission_to_eat_at_the_vine_does_not_grant_permission_to_carry_away_its_produce:
  fixes eating removing :: "'a"
    and onSiteMeal carriesAway allowed :: "'a \<Rightarrow> bool"
  assumes "onSiteMeal eating \<and> carriesAway removing"
    "\<forall> a. onSiteMeal a \<longrightarrow> allowed a"
    "\<forall> a. carriesAway a \<longrightarrow> \<not> allowed a"
  shows "(allowed eating \<and> \<not> allowed removing) \<and> eating \<noteq> removing"
  using assms by metis

lemma the_objection_from_landed_property_passing_to_daughters_needs_a_rule_extending_a_political_risk_to_every_such_inheritance:
  fixes estate :: "'c"
    and withoutSon passesToDaughter harmsCity :: "'c \<Rightarrow> bool"
  assumes "withoutSon estate"
    "\<forall> c. withoutSon c \<longrightarrow> passesToDaughter c"
    "\<forall> c. passesToDaughter c \<longrightarrow> harmsCity c"
  shows "passesToDaughter estate \<and> harmsCity estate"
  using assms by blast

lemma inheritance_by_a_daughter_in_the_absence_of_a_son_can_preserve_both_family_succession_and_the_tribal_allotment:
  fixes estate :: "'e"
    and lacksSon hasDaughter daughterSucceeds withinTribe familyRetains tribeRetains :: "'e \<Rightarrow> bool"
  assumes "lacksSon estate \<and> hasDaughter estate"
    "\<forall> e. lacksSon e \<longrightarrow> hasDaughter e \<longrightarrow> daughterSucceeds e"
    "\<forall> e. daughterSucceeds e \<longrightarrow> familyRetains e"
    "withinTribe estate"
    "\<forall> e. daughterSucceeds e \<longrightarrow> withinTribe e \<longrightarrow> tribeRetains e"
  shows "daughterSucceeds estate \<and> familyRetains estate \<and> tribeRetains estate"
  using assms by blast

lemma reversion_at_the_jubilee_would_destroy_every_sale_only_if_a_sale_had_to_convey_an_irrevocable_title:
  fixes allotment :: "'p"
    and reverts permanentlyAlienated effectiveSale :: "'p \<Rightarrow> bool"
  assumes "reverts allotment"
    "\<forall> p. reverts p \<longrightarrow> \<not> permanentlyAlienated p"
    "\<forall> p. effectiveSale p \<longrightarrow> permanentlyAlienated p"
  shows "\<not> effectiveSale allotment"
  using assms by blast

lemma the_exception_for_a_walled_town_depends_on_how_a_house_relates_to_the_original_tribal_allotment:
  fixes field rural urban :: "'p"
    and allotted servesAllotment urbanDwelling reverts mayPassPermanently :: "'p \<Rightarrow> bool"
  assumes "allotted field"
    "servesAllotment rural"
    "urbanDwelling urban"
    "\<forall> p. allotted p \<or> servesAllotment p \<longrightarrow> reverts p"
    "\<forall> p. urbanDwelling p \<longrightarrow> mayPassPermanently p"
    "\<forall> p. mayPassPermanently p \<longrightarrow> \<not> reverts p"
  shows "(reverts field \<and> reverts rural) \<and> (mayPassPermanently urban \<and> \<not> reverts urban) \<and> rural \<noteq> urban"
  using assms by metis

lemma a_creditor_retaining_a_pledge_and_a_creditor_fearing_loss_on_a_loan_concern_two_directions_of_return:
  fixes lender borrower :: "'p"
    and loan pledge :: "'g"
    and received :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and fearsLoss :: "'p \<Rightarrow> bool"
    and returns :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "received borrower loan \<and> received lender pledge"
    "fearsLoss lender"
    "returns lender pledge"
    "loan \<noteq> pledge"
  shows "(received borrower loan \<and> received lender pledge \<and> loan \<noteq> pledge) \<and> (fearsLoss lender \<and> returns lender pledge) \<and> \<not> (\<forall> p. fearsLoss p \<longrightarrow> \<not> returns p pledge)"
  using assms by blast

lemma preserving_a_debtors_essential_cloak_and_releasing_an_unpayable_debt_do_not_depend_on_denying_the_earlier_loan:
  fixes debtor :: "'p"
    and cloak :: "'g"
    and borrowed unable releaseYear remitted :: "'p \<Rightarrow> bool"
    and essential secured returnedToday :: "'g \<Rightarrow> bool"
  assumes "borrowed debtor \<and> unable debtor \<and> releaseYear debtor"
    "\<forall> p. borrowed p \<longrightarrow> unable p \<longrightarrow> releaseYear p \<longrightarrow> remitted p"
    "essential cloak \<and> secured cloak"
    "\<forall> g. essential g \<longrightarrow> secured g \<longrightarrow> returnedToday g"
  shows "(borrowed debtor \<and> remitted debtor) \<and> (secured cloak \<and> returnedToday cloak) \<and> \<not> (\<forall> p. remitted p \<longrightarrow> \<not> borrowed p)"
  using assms by blast

lemma the_priests_prayer_for_deposited_goods_and_an_oath_after_loss_leave_open_how_much_safeguarding_the_law_requires:
  fixes loss :: "'c"
    and entrusted oathAlone adequate :: "'c \<Rightarrow> bool"
  assumes "entrusted loss"
    "oathAlone loss"
    "\<forall> c. entrusted c \<longrightarrow> oathAlone c \<longrightarrow> \<not> adequate c"
  shows "entrusted loss \<and> \<not> adequate loss"
  using assms by blast

lemma unavoidable_loss_and_a_preventable_failure_of_custody_have_different_consequences_under_the_rule_for_deposits:
  fixes storm negligence :: "'c"
    and deposit unavoidable preventable sworn owedReplacement :: "'c \<Rightarrow> bool"
  assumes "(deposit storm \<and> unavoidable storm) \<and> (deposit negligence \<and> preventable negligence)"
    "\<forall> c. deposit c \<longrightarrow> unavoidable c \<longrightarrow> sworn c \<and> \<not> owedReplacement c"
    "\<forall> c. deposit c \<longrightarrow> preventable c \<longrightarrow> owedReplacement c"
  shows "(sworn storm \<and> \<not> owedReplacement storm) \<and> owedReplacement negligence \<and> \<not> (\<forall> c. deposit c \<longrightarrow> owedReplacement c)"
  using assms by blast

lemma the_analogy_from_a_landlords_rent_to_a_laborers_pay_transfers_a_payment_term_from_the_common_category_of_hire:
  fixes rent wage :: "'t"
    and hire mustPayToday :: "'t \<Rightarrow> bool"
  assumes "hire rent \<and> hire wage"
    "\<not> mustPayToday rent"
    "\<forall> x y. hire x \<longrightarrow> hire y \<longrightarrow> \<not> mustPayToday x \<longrightarrow> \<not> mustPayToday y"
  shows "\<not> mustPayToday wage"
  using assms by blast

lemma dependence_on_daily_earnings_supplies_an_urgency_missing_from_the_mere_description_of_both_contracts_as_hire:
  fixes worker lessor :: "'p"
    and receivesHire needsDailyPay canWait promptDue :: "'p \<Rightarrow> bool"
  assumes "receivesHire worker \<and> needsDailyPay worker"
    "receivesHire lessor \<and> canWait lessor"
    "\<forall> p. needsDailyPay p \<longrightarrow> promptDue p"
    "\<forall> p. canWait p \<longrightarrow> \<not> needsDailyPay p"
  shows "(receivesHire worker \<and> promptDue worker) \<and> (receivesHire lessor \<and> \<not> needsDailyPay lessor) \<and> \<not> (\<forall> p. receivesHire p \<longrightarrow> needsDailyPay p)"
  using assms by blast

lemma the_psalms_distinctive_gift_of_disclosed_judgments_varies_by_recipient_without_changing_the_identity_of_the_gift:
  fixes israel other :: "'n"
    and statute :: "'p"
    and disclosed :: "'n \<Rightarrow> 'p \<Rightarrow> bool"
    and receivedGift :: "'n \<Rightarrow> bool"
  assumes "disclosed israel statute \<and> \<not> disclosed other statute"
    "\<forall> n. disclosed n statute \<longrightarrow> receivedGift n"
  shows "receivedGift israel \<and> israel \<noteq> other \<and> \<not> (\<forall> n. disclosed n statute)"
  using assms by metis

lemma the_gleaning_reserved_for_the_poor_and_a_voluntary_transfer_of_another_portion_are_distinct_ways_of_sharing_private_property:
  fixes gleaning gift :: "'g"
    and held relief shared requiresHolderConsent :: "'g \<Rightarrow> bool"
  assumes "held gleaning"
    "relief gleaning"
    "\<forall> x. relief x \<longrightarrow> shared x"
    "\<not> requiresHolderConsent gleaning"
    "held gift \<and> requiresHolderConsent gift"
    "\<forall> x. requiresHolderConsent x \<longrightarrow> shared x"
  shows "(held gleaning \<and> shared gleaning \<and> \<not> requiresHolderConsent gleaning) \<and> (held gift \<and> shared gift \<and> requiresHolderConsent gift) \<and> gleaning \<noteq> gift"
proof -
  note share = shared_use_can_qualify_private_holding[where privatelyHeld=held and reliefDue=relief and sharedUse=shared and produce=gleaning, OF assms(1-3)]
  from share assms(4-6) show ?thesis by metis
qed

end
