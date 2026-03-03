From sflib Require Import sflib.
From Paco Require Import paco.

From PromisingLib Require Import Axioms.
From PromisingLib Require Import Basic.
From PromisingLib Require Import Language.

Require Import lang.Event.
Require Import lang.View.
Require Import lang.Cell.
Require Import lang.Memory.
Require Import lang.TView.
Require Import lang.Local.
Require Import lang.Thread.
Require Import lang.Configuration.

Require Import prop.PromiseConsistent.

Require Import opt.SimMemory.
Require Import opt.SimPromises.
Require Import opt.SimLocal.
Require Import opt.SimThread.
Require Import opt.Simulation.

Set Implicit Arguments.


Lemma tids_find
      tids ths_src ths_tgt
      tid
      (TIDS_SRC: tids = Threads.tids ths_src)
      (TIDS_TGT: tids = Threads.tids ths_tgt):
  (exists lang_src st_src lc_src, IdentMap.find tid ths_src = Some (existT _ lang_src st_src, lc_src)) <->
  (exists lang_tgt st_tgt lc_tgt, IdentMap.find tid ths_tgt = Some (existT _ lang_tgt st_tgt, lc_tgt)).
Proof.
  split; i; des.
  - destruct (IdentSet.mem tid tids) eqn:MEM.
    + rewrite TIDS_TGT in MEM.
      rewrite Threads.tids_o in MEM.
      destruct (IdentMap.find tid ths_tgt); ss.
      destruct p. destruct s. esplits; eauto.
    + rewrite TIDS_SRC in MEM.
      rewrite Threads.tids_o in MEM.
      destruct (IdentMap.find tid ths_src); ss.
  - destruct (IdentSet.mem tid tids) eqn:MEM.
    + rewrite TIDS_SRC in MEM.
      rewrite Threads.tids_o in MEM.
      destruct (IdentMap.find tid ths_src); ss.
      destruct p. destruct s. esplits; eauto.
    + rewrite TIDS_TGT in MEM.
      rewrite Threads.tids_o in MEM.
      destruct (IdentMap.find tid ths_tgt); ss.
Qed.

Lemma thread_rtc_step_rtc_step
      l
      ths1_src sc1_src mem1_src
      sc2_src mem2_src
      ths_tgt sc_tgt mem_tgt
      tid lang_src st1_src lc1_src st2_src lc2_src
      (TIDS: Threads.tids ths1_src = Threads.tids ths_tgt)
      (NOTIN: forall tid' lang_src st_src lc_src
                (FIND: IdentMap.find tid' ths1_src = Some (existT _ lang_src st_src, lc_src))
                (TID: ~ (tid = tid' \/ List.In tid' l)),
          Language.is_terminal _ st_src /\ Local.is_terminal lc_src)
      (IN: forall tid' lang_src st_src lc_src lang_tgt st_tgt lc_tgt
             (TID: tid = tid' \/ List.In tid' l),
          IdentMap.find tid' ths1_src = Some (existT _ lang_src st_src, lc_src) ->
          IdentMap.find tid' ths_tgt = Some (existT _ lang_tgt st_tgt, lc_tgt) ->
          exists sim_terminal,
            @sim_thread lang_src lang_tgt sim_terminal st_src lc_src sc1_src mem1_src st_tgt lc_tgt sc_tgt mem_tgt)
      (WF_SRC: Configuration.wf (Configuration.mk ths1_src sc1_src mem1_src))
      (WF_TGT: Configuration.wf (Configuration.mk ths_tgt sc_tgt mem_tgt))
      (FIND: IdentMap.find tid ths1_src = Some (existT _ lang_src st1_src, lc1_src))
      (STEPS: rtc (@Thread.tau_step lang_src)
                  (Thread.mk lang_src st1_src lc1_src sc1_src mem1_src)
                  (Thread.mk lang_src st2_src lc2_src sc2_src mem2_src))
      (MEMORY2: sim_memory mem2_src mem_tgt)
      (SC2: TimeMap.le sc2_src sc_tgt)
      (LOCAL: Local.promises lc2_src = Memory.bot):
  rtc Configuration.tau_step
      (Configuration.mk ths1_src sc1_src mem1_src)
      (Configuration.mk (IdentMap.add tid (existT _ lang_src st2_src, lc2_src) ths1_src) sc2_src mem2_src).
Proof.
  inv WF_SRC. inv WF. ss. exploit THREADS; eauto. i.
  exploit Thread.rtc_tau_step_future; eauto. s. i. des.
  generalize (rtc_tail STEPS). i. des.
  - inv H0. inv TSTEP. econs; eauto.
    econs. rewrite <- EVENT. econs; ss; eauto.
    + destruct e; ss.
    + ii. ss. esplits; eauto.
  - inv H.
    replace (IdentMap.add tid (existT _ lang_src st2_src, lc2_src) ths1_src) with ths1_src; auto.
    apply IdentMap.eq_leibniz. ii.
    rewrite -> IdentMap.gsident; auto.
Qed.

Lemma sim_thread_sim
      ths_src sc0_src mem0_src
      ths_tgt sc0_tgt mem0_tgt
      (TIDS: Threads.tids ths_src = Threads.tids ths_tgt)
      (SIM: forall tid lang_src st_src lc_src lang_tgt st_tgt lc_tgt,
          IdentMap.find tid ths_src = Some (existT _ lang_src st_src, lc_src) ->
          IdentMap.find tid ths_tgt = Some (existT _ lang_tgt st_tgt, lc_tgt) ->
          exists sim_terminal,
            @sim_thread lang_src lang_tgt sim_terminal st_src lc_src sc0_src mem0_src st_tgt lc_tgt sc0_tgt mem0_tgt)
  :
    sim ths_src sc0_src mem0_src ths_tgt sc0_tgt mem0_tgt.
Proof.
  remember (Threads.tids ths_src) as tids eqn:TIDS_SRC.
  rename TIDS into TIDS_TGT.
  revert ths_src sc0_src mem0_src ths_tgt sc0_tgt mem0_tgt tids TIDS_SRC TIDS_TGT SIM.
  pcofix CIH. i. pfold. ii. splits.
  - (* TERMINAL CASE *)
    assert (NOTIN: forall tid lang_src st_src lc_src
                     (FIND: IdentMap.find tid ths_src = Some (existT _ lang_src st_src, lc_src))
                     (TID: ~ List.In tid (IdentSet.elements tids)),
               Language.is_terminal _ st_src /\ Local.is_terminal lc_src).
    { i. destruct (IdentSet.mem tid tids) eqn:MEM.
      - exfalso. apply TID. rewrite IdentSet.mem_spec in MEM.
        rewrite <- IdentSet.elements_spec1 in MEM.
        clear - MEM. induction MEM; [econs 1|econs 2]; auto.
      - rewrite TIDS_SRC in MEM. rewrite Threads.tids_o in MEM.
        destruct (IdentMap.find tid ths_src) eqn:IFIND; [inv MEM|]. ss. }
    assert (IN: forall tid lang_src st_src lc_src lang_tgt st_tgt lc_tgt
                  (TID: List.In tid (IdentSet.elements tids)),
               IdentMap.find tid ths_src = Some (existT _ lang_src st_src, lc_src) ->
               IdentMap.find tid ths_tgt = Some (existT _ lang_tgt st_tgt, lc_tgt) ->
               exists sim_terminal,
                 @sim_thread lang_src lang_tgt sim_terminal st_src lc_src sc0_src mem0_src st_tgt lc_tgt sc0_tgt mem0_tgt).
    { eauto. }
    assert (TIDS_MEM: forall tid, List.In tid (IdentSet.elements tids) -> IdentSet.mem tid tids = true).
    { i. rewrite IdentSet.mem_spec.
      rewrite <- IdentSet.elements_spec1.
      eapply SetoidList.In_InA; auto. }
    assert (NODUP: List.NoDup (IdentSet.elements tids)).
    { specialize (IdentSet.elements_spec2w tids). i.
      clear - H. induction H; econs; eauto. }
    revert NOTIN IN TIDS_MEM NODUP.
    move tids at top. clear SIM. revert_until CIH.
    induction (IdentSet.elements tids); i.
    { right. esplits; eauto. ii. exploit NOTIN; eauto. }
    destruct (IdentMap.find a ths_src) as [[[lang_src st_src] lc_src]|] eqn:ASRC;
      destruct (IdentMap.find a ths_tgt) as [[[lang_tgt st_tgt] lc_tgt]|] eqn:ATGT; cycle 1.
    { exploit tids_find; [apply TIDS_SRC|apply TIDS_TGT|..]. i. des.
      exploit x0; eauto. i. des. rewrite ATGT in x2. inv x2. }
    { exploit tids_find; [apply TIDS_SRC|apply TIDS_TGT|..]. i. des.
      exploit x1; eauto. i. des. rewrite ASRC in x2. inv x2. }
    { exploit IHl; [exact TIDS_SRC|exact TIDS_TGT|exact SC1|exact MEMORY1|..]; eauto; i.
      - eapply NOTIN; eauto. ii. inv H; ss. congr.
      - eapply IN; eauto. econs 2; eauto.
      - eapply TIDS_MEM; eauto. econs 2; eauto.
      - inv NODUP. ss.
    }
    generalize WF_SRC. intro X. inv X. ss. inv WF. exploit THREADS; eauto. i.
    generalize WF_TGT. intro X. inv X. ss. inv WF. exploit THREADS0; eauto. i.
    exploit (IN a); eauto. i. des.
    exploit TERMINAL_TGT; eauto. i. des.
    hexploit Local.terminal_promise_consistent; eauto. i.
    punfold x2.
    assert (MEM_FUTURE_SRC_W: Memory.future_weak mem0_src mem1_src).
    { eapply Memory.future_future_weak; eauto. }
    assert (MEM_FUTURE_TGT_W: Memory.future_weak mem0_tgt mem1_tgt).
    { eapply Memory.future_future_weak; eauto. }
    pose proof
      (x2
         sc1_src mem1_src
         sc1_tgt mem1_tgt
         SC1 MEMORY1
         SC_FUTURE_SRC SC_FUTURE_TGT
         MEM_FUTURE_SRC_W MEM_FUTURE_TGT_W
         x0 x1
         SC SC0 MEM MEM0
         H) as SIMA.
    des.
    exploit TERMINAL; eauto. i. des.
    + (* failure *)
      left. unfold Thread.steps_failure in FAILURE. des.
      exploit Thread.rtc_tau_step_future; try exact STEPS; eauto. s. i. des.
      exploit Thread.step_future; try exact FAILURE; eauto. s. i. des.
      unfold Configuration.steps_failure.
      destruct e3. ss.
      esplits; [refl|]. econs; eauto.
    + (* non-failure *)
      exploit thread_rtc_step_rtc_step; try exact STEPS; eauto; i.
      { guardH TID. exploit IN; try eapply TID; eauto. i. des.
        esplits.
        eapply sim_thread_future; try exact x1;
          eauto using Memory.future_future_weak. }
      { inv THREAD. eapply sim_local_memory_bot; eauto. }
      exploit Configuration.rtc_step_future; try eapply x3; eauto. s. i. des.
      exploit IHl; [| |exact SC2|exact MEMORY|..]; try exact WF2; try exact WF_TGT;
        try exact SC_FUTURE_TGT; try exact MEM_FUTURE_TGT;
          try (etrans; [exact SC_FUTURE_SRC|exact SC_FUTURE]);
          try (etrans; [exact MEM_FUTURE_SRC|exact MEM_FUTURE]); eauto; i.
      { rewrite Threads.tids_add. rewrite IdentSet.add_mem; eauto. }
      { rewrite IdentMap.gsspec in FIND. revert FIND. condtac; ss; i.
        - subst. Configuration.simplify. split; auto.
          inv THREAD. econs. eapply sim_local_memory_bot; eauto.
        - eapply NOTIN; eauto. ii. des; ss. subst. ss. }
      { rewrite IdentMap.gsspec in H0. revert H0. condtac; ss; i.
        - subst. inv NODUP. congr.
        - exploit IN; eauto. }
      { inv NODUP. ss. }
      destruct x4 as [FAILURE|IHRES].
      * left.
        unfold Configuration.steps_failure in FAILURE.
        destruct FAILURE as [tid_fail [c2 [c3 [STEPS0 STEPFAIL]]]].
        assert (STEPS02:
                  rtc Configuration.tau_step
                      (Configuration.mk ths_src sc1_src mem1_src)
                      c2).
        { clear - x3 STEPS0.
          revert c2 STEPS0.
          induction x3; i.
          - exact STEPS0.
          - econs 2; eauto.
        }
        unfold Configuration.steps_failure.
        exists tid_fail, c2, c3. split.
        { exact STEPS02. }
        { exact STEPFAIL. }
      * right.
        destruct IHRES as [ths2_src [sc2_src0 [mem2_src0 [STEPS1 [SC3 [MEM3 TERMINAL_THS]]]]]].
        assert (STEPS02:
                  rtc Configuration.tau_step
                      (Configuration.mk ths_src sc1_src mem1_src)
                      (Configuration.mk ths2_src sc2_src0 mem2_src0)).
        { clear - x3 STEPS1.
          revert ths2_src sc2_src0 mem2_src0 STEPS1.
          induction x3; i.
          - exact STEPS1.
          - econs 2; eauto.
        }
        exists ths2_src, sc2_src0, mem2_src0. split.
        { exact STEPS02. }
        { esplits; eauto. }
  - (* STEP CASE *)
    i. inv STEP_TGT.
    + destruct e2. ss.
      destruct (IdentMap.find tid_tgt ths_src) as [[[lang_src st_src] lc_src]|] eqn:FIND_SRC; cycle 1.
      { remember (Threads.tids ths_src) as tids eqn:TIDS_SRC.
        exploit tids_find; [exact TIDS_SRC|exact TIDS_TGT|..]. i. des.
        exploit x1; eauto. i. des. rewrite FIND_SRC in x2. inv x2. }
      inv WF_SRC. inv WF_TGT. inv WF. inv WF0. ss.
      exploit SIM; eauto. i. des.
      exploit sim_thread_future; eauto using Memory.future_future_weak. i.
      exploit sim_thread_plus_step; try exact STEPS; try exact x1;
        eauto using Memory.future_future_weak.
      { inv STEP; inv STEP0. inv LOCAL. inv LOCAL0. ss. }
      s. i. des; ss.
      left.
      unfold Thread.steps_failure in FAILURE. des.
      unfold Configuration.steps_failure.
      destruct e3. ss.
      esplits; eauto. econs; eauto.
    + destruct e2. ss.
      destruct (IdentMap.find tid_tgt ths_src) as [[[lang_src st_src] lc_src]|] eqn:FIND_SRC; cycle 1.
      { remember (Threads.tids ths_src) as tids eqn:TIDS_SRC.
        exploit tids_find; [exact TIDS_SRC|exact TIDS_TGT|..]. i. des.
        exploit x1; eauto. i. des. rewrite FIND_SRC in x2. inv x2. }
      inv WF_SRC. inv WF_TGT. inv WF. inv WF0. ss.
      assert (CONS: Local.promise_consistent lc3).
      { exploit Thread.rtc_tau_step_future; eauto. s. i. des.
        exploit Thread.step_future; eauto. s. i. des.
        hexploit consistent_promise_consistent; eauto. }
      exploit SIM; eauto. i. des.
      exploit sim_thread_future; eauto using Memory.future_future_weak. i.
      exploit sim_thread_plus_step; try exact STEPS; try exact x1;
        eauto using Memory.future_future_weak.
      s. i. des.
      * left.
        unfold Thread.steps_failure in FAILURE. des.
        unfold Configuration.steps_failure.
        destruct e3. ss.
        esplits; eauto. econs; eauto.
      * right. inv STEP0.
        { generalize (rtc_tail STEPS0). intro X. des.
          - inv X0. inv TSTEP. ss.
            rewrite <- EVENT0. rewrite <- EVENT1. esplits; eauto.
            + econs 2. econs; eauto.
              * destruct e; ss.
              * eapply sim_thread_consistent; eauto.
            + ss. right. eapply CIH.
              * rewrite Threads.tids_add. rewrite IdentSet.add_mem; ss.
                rewrite Threads.tids_o. rewrite FIND_SRC. ss.
              * rewrite TIDS_TGT.
                rewrite Threads.tids_add. rewrite IdentSet.add_mem; ss.
                rewrite Threads.tids_o. rewrite TID. ss.
              * i. Configuration.simplify; [eexists; eauto|].
                exploit Thread.rtc_tau_step_future; try exact STEPS; eauto. s. i. des.
                exploit Thread.step_future; try exact STEP; eauto. s. i. des.
                exploit Thread.rtc_tau_step_future; try exact X; eauto. s. i. des.
                exploit Thread.step_future; try exact STEP0; eauto. s. i. des.
	                edestruct (SIM _ _ _ _ _ _ _ H H0) as [sim_terminal0 SIM_TH].
	                eexists.
	                eapply sim_thread_future; [exact SIM_TH|..].
	                all: (etrans; [eauto using Memory.future_future_weak|etrans; eauto using Memory.future_future_weak]).
          - ss. inv X. esplits; eauto.
            + destruct e0; ss; eauto. all: econs; eauto.
            + right. eapply CIH; ss.
              * rewrite TIDS_TGT.
                rewrite Threads.tids_add. rewrite IdentSet.add_mem; ss.
                rewrite Threads.tids_o. rewrite TID. ss.
              * i. Configuration.simplify.
                { rewrite FIND_SRC in H. inv H. Configuration.simplify.
                  eexists; eauto. }
                { exploit Thread.rtc_tau_step_future; try exact STEPS; eauto. s. i. des.
                  exploit Thread.step_future; try exact STEP; eauto. s. i. des.
	                  edestruct (SIM _ _ _ _ _ _ _ H H0) as [sim_terminal0 SIM_TH].
	                  eexists.
	                  eapply sim_thread_future; try exact SIM_TH; eauto using Memory.future_future_weak;
	                    try sfby (etrans; [eauto using Memory.future_future_weak|etrans; eauto using Memory.future_future_weak]). }
        }
        { esplits; eauto.
          - rewrite <- EVENT0.
            econs 2. econs; eauto.
            + destruct e0, e_src; ss.
            + eapply sim_thread_consistent; eauto.
          - ss. right. eapply CIH.
            + rewrite Threads.tids_add. rewrite IdentSet.add_mem; ss.
              rewrite Threads.tids_o. rewrite FIND_SRC. ss.
            + rewrite TIDS_TGT.
              rewrite Threads.tids_add. rewrite IdentSet.add_mem; ss.
              rewrite Threads.tids_o. rewrite TID. ss.
            + i. Configuration.simplify; [eexists; eauto|].
              exploit Thread.rtc_tau_step_future; try exact STEPS; eauto. s. i. des.
              exploit Thread.step_future; try exact STEP; eauto. s. i. des.
              exploit Thread.rtc_tau_step_future; try exact STEPS0; eauto. s. i. des.
	              exploit Thread.step_future; try exact STEP1; eauto. s. i. des.
	              edestruct (SIM _ _ _ _ _ _ _ H H0) as [sim_terminal0 SIM_TH].
	              eexists.
	              eapply sim_thread_future; [exact SIM_TH|..].
	              all: (etrans; [eauto using Memory.future_future_weak|etrans; eauto using Memory.future_future_weak]). }
Unshelve.
  { auto. }
Qed.
