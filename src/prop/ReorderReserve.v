From Stdlib Require Import Lia.
From Stdlib Require Import RelationClasses.

From sflib Require Import sflib.
From Paco Require Import paco.

From PromisingLib Require Import Axioms.
From PromisingLib Require Import Basic.
From PromisingLib Require Import DataStructure.
From PromisingLib Require Import DenseOrder.
From PromisingLib Require Import Language.

Require Import lang.Event.
Require Import lang.Time.
Require Import lang.View.
Require Import lang.Cell.
Require Import lang.Memory.
Require Import lang.TView.
Require Import lang.Local.
Require Import lang.Thread.
Require Import lang.Configuration.

Require Import prop.PromiseConsistent.
Require Import prop.ReorderPromise.
Require Import prop.ReorderPromises.
Require Import prop.MemoryReorder.
Require Import lang.MemoryFacts.
Require Import prop.Pred.
Require Import prop.MemoryProps.

Set Implicit Arguments.



Lemma reorder_abort_reserve
      lang
      pf th0 th1 th2
      (STEP0: @Thread.step lang pf ThreadEvent.failure th0 th1)
      (STEP1: Thread.reserve_step th1 th2)
  :
    exists th1',
      (<<STEP0: Thread.reserve_step th0 th1'>>) /\
      (<<STEP1: Thread.step pf ThreadEvent.failure th1' th2>>).
Proof.
  inv STEP1. inv STEP; inv STEP1; inv LOCAL.
  inv STEP0; inv STEP. inv LOCAL. inv LOCAL0. esplits.
  { econs; eauto. econs; eauto. econs; eauto.
    econs; eauto. }
  { econs 2; eauto. econs; eauto. econs; eauto. econs.
    ii. inv PROMISE. erewrite Memory.add_o in PROMISE0; eauto. des_ifs.
    eapply CONSISTENT; eauto. }
Qed.

Lemma reorder_abort_reserves
      lang
      pf th0 th1 th2
      (STEP: Thread.step pf ThreadEvent.failure th0 th1)
      (STEPS: rtc (@Thread.reserve_step lang) th1 th2)
  :
    exists th1',
      (<<STEPS: rtc (@Thread.reserve_step lang) th0 th1'>>) /\
      (<<STEP: Thread.step pf ThreadEvent.failure th1' th2>>).
Proof.
  ginduction STEPS; eauto. i.
  exploit reorder_abort_reserve; eauto. i. des.
  exploit IHSTEPS; eauto. i. des. esplits.
  { econs 2; eauto. }
  { eauto. }
Qed.

Lemma reorder_reserve_promise
      prom0 mem0
      prom1 mem1
      prom2 mem2
      loc1 from1 to1
      loc2 from2 to2 msg2 kind2
      (STEP1: Memory.promise prom0 mem0 loc1 from1 to1 Message.reserve prom1 mem1 Memory.op_kind_add)
      (STEP2: Memory.promise prom1 mem1 loc2 from2 to2 msg2 prom2 mem2 kind2):
  (loc1 = loc2 /\ from1 = from2 /\ to1 = to2 /\ msg2 = Message.reserve /\ kind2 = Memory.op_kind_cancel /\
   prom0 = prom2 /\ mem0 = mem2) \/
  (exists prom1' mem1',
      <<STEP1: Memory.promise prom0 mem0 loc2 from2 to2 msg2 prom1' mem1' kind2>> /\
      <<STEP2: Memory.promise prom1' mem1' loc1 from1 to1 Message.reserve prom2 mem2 Memory.op_kind_add>>).
Proof.
  inv STEP1. inv STEP2; ss.
  - (* reserve/add *)
    exploit MemoryReorder.add_add; try exact PROMISES; try exact PROMISES0; eauto. i. des.
    exploit MemoryReorder.add_add; try exact MEM; try exact MEM0; eauto. i. des.
    right. esplits.
    + econs; eauto; try congr.
      i. exploit Memory.add_get1; try exact MEM; eauto.
    + econs; eauto. ss.
  - (* reserve/split *)
    exploit MemoryReorder.add_split; try exact PROMISES; try exact PROMISES0; eauto. i.
    des; clarify.
    + exploit MemoryReorder.add_split; try exact MEM; try exact MEM0; eauto. i. des; [congr|].
      right. esplits.
      * econs 2; eauto.
      * econs; eauto. ss.
  - (* reserve/lower *)
    des. subst.
    exploit MemoryReorder.add_lower; try exact PROMISES; try exact PROMISES0; eauto. i.
    des; clarify.
    + exploit MemoryReorder.add_lower; try exact MEM; try exact MEM0; eauto. i. des; [congr|].
      right. esplits.
      * econs; eauto.
      * econs; eauto. ss.
  - (* reserve/cancel *)
    destruct (classic ((loc1, to1) = (loc2, to2))).
    + inv H.
      exploit MemoryReorder.add_remove_same; try exact PROMISES0; eauto. i. des. subst.
      exploit MemoryReorder.add_remove_same; try exact MEM0; eauto. i. des. subst.
      left. splits; auto.
    + exploit MemoryReorder.add_remove; try exact PROMISES0; eauto. i. des.
      exploit MemoryReorder.add_remove; try exact MEM0; eauto. i. des.
      right. exists mem1', mem1'0. splits.
      * econs 4; eauto.
      * econs.
        { exact ADD2. }
        { exact ADD0. }
        { exact TS. }
        { i. discriminate. }
Qed.

Lemma reorder_promise_reserve_promise
      lc0 mem0
      lc1 mem1
      lc2 mem2
      loc1 from1 to1
      loc2 from2 to2 msg2 kind2
      (STEP1: Local.promise_step lc0 mem0 loc1 from1 to1 Message.reserve lc1 mem1 Memory.op_kind_add)
      (STEP2: Local.promise_step lc1 mem1 loc2 from2 to2 msg2 lc2 mem2 kind2):
  (loc1 = loc2 /\ from1 = from2 /\ to1 = to2 /\ msg2 = Message.reserve /\ kind2 = Memory.op_kind_cancel /\
   lc0 = lc2 /\ mem0 = mem2) \/
  (exists lc1' mem1',
      <<STEP1: Local.promise_step lc0 mem0 loc2 from2 to2 msg2 lc1' mem1' kind2>> /\
      <<STEP2: Local.promise_step lc1' mem1' loc1 from1 to1 Message.reserve lc2 mem2 Memory.op_kind_add>>).
Proof.
  inv STEP1. inv STEP2. ss.
  exploit reorder_reserve_promise; eauto. i. des; subst.
  { left. splits; auto. destruct lc0; auto. }
  right. esplits.
  { econs; eauto. inv STEP2.
    eapply memory_concrete_le_closed_msg; try apply CLOSED0.
    ii. erewrite (@Memory.add_o mem2 mem1') in GET; eauto. des_ifs. }
  { econs; eauto. econs. }
Qed.

Lemma add_non_synch_loc loc0 prom0 loc1 from to msg prom1
      (NONSYNCH: Memory.nonsynch_loc loc0 prom1)
      (ADD: Memory.add prom0 loc1 from to msg prom1)
  :
    Memory.nonsynch_loc loc0 prom0.
Proof.
  ii. eapply Memory.add_get1 in GET; eauto.
  des_ifs. exploit NONSYNCH; eauto.
Qed.

Lemma add_non_synch prom0 loc from to msg prom1
      (NONSYNCH: Memory.nonsynch prom1)
      (ADD: Memory.add prom0 loc from to msg prom1)
  :
    Memory.nonsynch prom0.
Proof.
  ii. eapply Memory.add_get1 in GET; eauto.
  des_ifs. exploit NONSYNCH; eauto.
Qed.

Lemma reorder_reserve_fence
      lc0 mem0
      lc1 mem1
      lc2
      loc1 from1 to1
      ord1 ord2 sc0 sc1
      (STEP1: Local.promise_step lc0 mem0 loc1 from1 to1 Message.reserve lc1 mem1 Memory.op_kind_add)
      (STEP2: Local.fence_step lc1 sc0 ord1 ord2 lc2 sc1)
  :
    exists lc1',
      (<<STEP1: Local.fence_step lc0 sc0 ord1 ord2 lc1' sc1>>) /\
      (<<STEP2: Local.promise_step lc1' mem0 loc1 from1 to1 Message.reserve lc2 mem1 Memory.op_kind_add>>).
Proof.
  inv STEP1. inv STEP2. ss. esplits.
  - econs; eauto.
    + inv PROMISE. i. eapply add_non_synch; eauto.
    + i. ss. subst. erewrite PROMISES in *; auto.
      inv PROMISE. eapply Memory.add_get0 in PROMISES0. des.
      erewrite Memory.bot_get in *. ss.
  - econs; eauto.
Qed.

Lemma reorder_reserve_read
      lc0 mem0
      lc1 mem1
      lc2
      loc1 from1 to1
      loc2 to2 val2 released2 ord2
      (STEP1: Local.promise_step lc0 mem0 loc1 from1 to1 Message.reserve lc1 mem1 Memory.op_kind_add)
      (STEP2: Local.read_step lc1 mem1 loc2 to2 val2 released2 ord2 lc2)
  :
    exists lc1',
      (<<STEP1: Local.read_step lc0 mem0 loc2 to2 val2 released2 ord2 lc1'>>) /\
      (<<STEP2: Local.promise_step lc1' mem0 loc1 from1 to1 Message.reserve lc2 mem1 Memory.op_kind_add>>).
Proof.
  inv STEP1. inv STEP2. esplits; eauto.
  { econs; eauto. inv PROMISE.
    erewrite Memory.add_o in GET; eauto. des_ifs. eauto. }
  { econs; eauto. }
Qed.

Lemma reorder_reserve_write
      lc0 sc0 mem0
      lc1 mem1
      lc2 sc2 mem2
      loc1 from1 to1
      loc2 from2 to2 val2 releasedm2 released2 ord2 kind2
      (STEP1: Local.promise_step lc0 mem0 loc1 from1 to1 Message.reserve lc1 mem1 Memory.op_kind_add)
      (STEP2: Local.write_step lc1 sc0 mem1 loc2 from2 to2 val2 releasedm2 released2 ord2 lc2 sc2 mem2 kind2)
  :
    exists lc1' mem1',
      (<<STEP1: Local.write_step lc0 sc0 mem0 loc2 from2 to2 val2 releasedm2 released2 ord2 lc1' sc2 mem1' kind2>>) /\
      (<<STEP2: Local.promise_step lc1' mem1' loc1 from1 to1 Message.reserve lc2 mem2 Memory.op_kind_add>>).
Proof.
  inv STEP1. inv STEP2. ss. inv WRITE.
  exploit reorder_reserve_promise.
  { eapply PROMISE. }
  { eapply PROMISE0. }
  i. des; clarify.
  i. des; clarify.
  assert (LOCTS: (loc1, to1) <> (loc2, to2)).
  { ii. clarify. inv PROMISE.
    eapply Memory.add_get0 in MEM. des. inv PROMISE0; ss.
    { eapply Memory.add_get0 in MEM. des. clarify. }
    { des. subst. eapply Memory.split_get0 in MEM. des. clarify. }
    { des. subst. eapply Memory.lower_get0 in MEM. des. clarify. }
  }
  exploit MemoryReorder.add_remove; eauto.
  { inv STEP2. eauto. }
  i. des. esplits.
  { econs; eauto.
    - econs; eauto.
    - intro ORDW. inv PROMISE.
      eapply add_non_synch_loc.
      + eapply RELEASE; eauto.
      + eassumption. }
  { econs; eauto. ss. inv STEP2. econs; eauto.
    econs. }
Qed.

Lemma reorder_reserve_step
      lang
      pf1 pf2 e1 e2 th0 th1 th2
      (STEP1: @Thread.step lang pf1 e1 th0 th1)
      (STEP2: Thread.step pf2 e2 th1 th2)
      (RESERVE: ThreadEvent.is_reserve e1)
  :
  (exists th1',
    (<<STEP1: Thread.step pf2 e2 th0 th1'>>) /\
    (<<STEP2: Thread.step pf1 e1 th1' th2>>)) \/
  (th2 = th0 /\ <<CANCEL: ThreadEvent.is_cancel e2>>)
.
Proof.
  unfold ThreadEvent.is_reserve in *. des_ifs.
  inv STEP1; inv STEP; [|inv LOCAL]. ss.
  inv STEP2; ss.
  - inv STEP. ss. exploit reorder_promise_reserve_promise; eauto.
    i. des; clarify; eauto.
    left. esplits.
    + econs 1. econs.
      * exact STEP1.
      * ss.
    + econs 1. econs.
      * exact STEP2.
      * ss.
  - left. inv STEP. ss. inv LOCAL0; ss.
    + esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs. }
      * econs 1. econs.
        { exact LOCAL. }
        { ss. }
    + exploit reorder_reserve_read; eauto. i. des. esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs; eauto. }
      * econs 1. econs.
        { exact STEP2. }
        { ss. }
    + exploit reorder_reserve_write; eauto. i. des. esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs; eauto. }
      * econs 1. econs.
        { exact STEP2. }
        { ss. }
    + exploit reorder_reserve_read; eauto. i. des.
      rename STEP1 into READ.
      rename STEP2 into PROMISE_READ.
      exploit reorder_reserve_write; eauto. i. des.
      rename STEP1 into WRITE.
      rename STEP2 into PROMISE_WRITE.
      esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs; eauto. }
      * econs 1. econs.
        { exact PROMISE_WRITE. }
        { ss. }
    + exploit reorder_reserve_fence; eauto. i. des. esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs; eauto. }
      * econs 1. econs.
        { exact STEP2. }
        { ss. }
    + exploit reorder_reserve_fence; eauto. i. des. esplits.
      * econs 2. econs.
        { exact STATE. }
        { econs; eauto. }
      * econs 1. econs.
        { exact STEP2. }
        { ss. }
    + esplits.
      * econs 2. econs; eauto.
        econs. econs. inv LOCAL. inv LOCAL1. inv PROMISE.
        ii. eapply Memory.add_get1 in PROMISE; eauto.
      * econs 1. econs.
        { exact LOCAL. }
        { ss. }
Qed.

Lemma reorder_reserves_step
      lang
      pf e2 th0 th1 th2
      (STEPS1: rtc (@Thread.reserve_step lang) th0 th1)
      (STEP2: Thread.step pf e2 th1 th2)
  :
    (exists th1',
        (<<STEP1: Thread.step pf e2 th0 th1'>>) /\
        (<<STEPS2: rtc (@Thread.reserve_step lang) th1' th2>>)) \/
    ((<<STEPS1: rtc (@Thread.reserve_step lang) th0 th2>>) /\ (<<CANCEL: ThreadEvent.is_cancel e2>>))
.
Proof.
  eapply Operators_Properties.clos_rt_rt1n_iff in STEPS1.
  eapply Operators_Properties.clos_rt_rtn1_iff in STEPS1.
  ginduction STEPS1; i.
  - esplits; eauto.
  - inv H. exploit reorder_reserve_step.
    { eapply STEP. }
    { eapply STEP2. }
    { ss. }
    i. des.
    { exploit IHSTEPS1; try apply STEP1. i. des.
      - left. esplits.
        + eauto.
        + etrans.
          { eauto. }
          { econs 2; [|refl]. econs; eauto. }
      - right. esplits; eauto. etrans.
        + eauto.
        + econs 2; [|refl]. econs; eauto.
    }
    { subst. right.
      eapply Operators_Properties.clos_rt_rtn1_iff in STEPS1.
      eapply Operators_Properties.clos_rt_rt1n_iff in STEPS1. auto. }
Qed.

Lemma reorder_reserves_opt_step
      lang
      e2 th0 th1 th2
      (STEPS1: rtc (@Thread.reserve_step lang) th0 th1)
      (STEP2: Thread.opt_step e2 th1 th2)
  :
    (exists th1',
        (<<STEP1: Thread.opt_step e2 th0 th1'>>) /\
        (<<STEPS2: rtc (@Thread.reserve_step lang) th1' th2>>)) \/
    ((<<STEPS1: rtc (@Thread.reserve_step lang) th0 th2>>) /\ (<<CANCEL: ThreadEvent.is_cancel e2>>)).
Proof.
  inv STEP2.
  { left. esplits; eauto. econs 1. }
  { exploit reorder_reserves_step; eauto. i. des.
    { left. esplits; eauto. econs 2; eauto. }
    { right. esplits; eauto. }
  }
Qed.

Lemma reorder_reserves_opt_step2
      lang
      e2 th0 th1 th2
      (STEPS1: rtc (@Thread.reserve_step lang) th0 th1)
      (STEP2: Thread.opt_step e2 th1 th2)
  :
    exists th1' e2',
      (<<STEP1: Thread.opt_step e2' th0 th1'>>) /\
      (<<STEPS2: rtc (@Thread.reserve_step lang) th1' th2>>) /\
      __guard__(e2' = e2 \/ e2' = ThreadEvent.silent /\ <<CANCEL: ThreadEvent.is_cancel e2>>).
Proof.
  unguard. inv STEP2.
  { esplits.
    { econs 1. }
    { eauto. }
    { auto. }
  }
  { exploit reorder_reserves_step; eauto. i. des.
    { esplits; eauto. econs 2; eauto. }
    { esplits; eauto. econs 1; eauto. }
  }
Qed.

Lemma steps_not_reserves_reserves
      P lang th0 th2
      (STEPS: rtc (tau (@pred_step P lang)) th0 th2)
  :
    exists th1,
      (<<STEPS1: rtc (tau (@pred_step (P /1\ fun e => ~ ThreadEvent.is_reserve e) _)) th0 th1>>) /\
      (<<STEPS2: rtc (@Thread.reserve_step _) th1 th2>>)
.
Proof.
  eapply Operators_Properties.clos_rt_rt1n_iff in STEPS.
  eapply Operators_Properties.clos_rt_rtn1_iff in STEPS.
  ginduction STEPS; i.
  - esplits; eauto.
  - inv H. inv TSTEP. inv STEP.
    hexploit IHSTEPS; eauto. i. des.
    destruct (classic (ThreadEvent.is_reserve e)).
    + unfold ThreadEvent.is_cancel in H. des_ifs. esplits.
      * eapply STEPS1.
      * etrans; eauto. econs 2; [|refl].
        unfold ThreadEvent.is_reserve in *. des_ifs. econs; eauto.
    + exploit reorder_reserves_step.
      { eapply STEPS2. }
      { eapply STEP0. }
      i. des; eauto. esplits.
      * etrans.
        { eauto. }
        { econs 2; [|refl]. econs; eauto.
          econs; eauto. econs; eauto. }
      * eauto.
Qed.
