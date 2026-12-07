import Proofs.Discv5RequestMessageX86_64Grants

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 14000

theorem Replay.prefix_bound {base stop : Address} {s a b : Cpu} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (rb : b.rip = stop) : x.length ≤ y.length := by
  induction left generalizing b y with
  | done => simp
  | next _ outside fetched _ ih =>
    cases right with
    | done => exact False.elim (outside rb)
    | next _ _ other rest =>
      cases Option.some.inj (fetched.symm.trans other)
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using ih rest rb

def encodeTrace (s : Cpu) : List Access :=
  if requestType s = 1#8 then pingTrace s (pingCanonical s) else findnodeTrace s

def fullTrace (s : Cpu) : List Access :=
  prepareTrace s ++ (callEvent s 14 :: (storeTrace s).map adaptStore) ++ dispatchTrace s ++
    encodeTrace s ++ (callEvent s 44 :: finishCanonical s) ++ restoreTrace s

structure Execution (auth : Authority) (s t : Cpu) (trace : List Access) : Prop where
  retires : completed s t trace
  exactTrace : trace = fullTrace s
  allowed : TraceGranted auth s trace
  bound : trace.length ≤ 1750
  stack : t.regs.rsp = s.regs.rsp + 8#64
  context : ambient t = ambient s
  kept : saved s t
  frame : Frame s t.mem
  result : ∃ bytes, reference (requestIdValue s) (requestType s) (sequence s) (distances s) = .ok bytes ∧
    Copy.X86_64.readBytes t.mem (destination s) bytes.length = bytes

theorem execute (store : CheckedStore) (uint : CheckedUInt) (finish : CheckedFinish)
    (head : MsgFinish.X86_64.CheckedHeader) (copy : MsgFinish.X86_64.CheckedCopy) {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    ∃ (t : Cpu) (trace : List Access), Execution auth s t trace := by
  obtain ⟨a, before, ready⟩ := prepare entry
  obtain ⟨b, stored, storeDone, storeSafe⟩ := call_store store entry ready
  obtain ⟨c, inspected, choose⟩ := dispatch entry storeDone
  have path : ∃ d, Replay s.rip (continuation s) c (encodeTrace s) d ∧
      FinishReady s d ∧ (encodeTrace s).length ≤ 247 ∧ TraceGranted auth s (encodeTrace s) := by
    by_cases ping : requestType s = 1#8
    · rw [if_pos ping] at choose
      obtain ⟨d, encoded, args, bound, allowed⟩ := ping_path uint entry ping choose
      rw [encodeTrace, if_pos ping]
      refine ⟨d, encoded, args, ?_, allowed⟩
      simp only [pingTrace, List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    · rw [if_neg ping] at choose
      simpa only [encodeTrace, if_neg ping] using findnode_path uint entry ping choose
  obtain ⟨d, encoded, args, nEncode, encodeSafe⟩ := path
  obtain ⟨f, trace, finalized, atTail, sp, observed, nFinish, exactFinish, finishSafe⟩ :=
    call_finish finish head copy entry args
  rw [exactFinish] at finalized nFinish finishSafe
  obtain ⟨t, restored, returned, finalSP, _, kept, stable, frame, mem⟩ := restore entry atTail sp
  have ref : reference (requestIdValue s) (requestType s) (sequence s) (distances s) =
      .ok (MsgFinish.reference (messageType (requestType s)) (payloadBytes s)) := by
    by_cases ping : requestType s = 1#8
    · have exactRef := typed_reference (requestIdValue s) (requestType s) (sequence s) [] (by decide)
      have refEq : reference (requestIdValue s) (requestType s) (sequence s) (distances s) =
          reference (requestIdValue s) (requestType s) (sequence s) [] := by
        unfold reference message
        simp only [if_pos (show requestType s = (1 : BitVec 8) from ping)]
      have payloadEq : payloadBytes s = payload (requestIdValue s) (requestType s) (sequence s) [] := by
        unfold payloadBytes payload
        simp only [if_pos (show requestType s = (1 : BitVec 8) from ping)]
      rwa [refEq, payloadEq]
    · exact typed_reference _ _ _ _ (by rw [distance_list_len]; exact entry.distanceFits ping)
  let child := finishChild s.rip d
  have refLen : (MsgFinish.reference (messageType (requestType s)) (payloadBytes s)).length =
      (MsgFinish.X86_64.output child).size := by
    have known := MsgFinish.X86_64.encoded_size child
    unfold MsgFinish.X86_64.encoded at known
    have kind : MsgFinish.X86_64.kind child = messageType (requestType s) := args.tag
    rw [kind, child_payload entry args] at known
    exact known
  have live : t.ms = none := (congrArg Cpu.ms stable).trans entry.running
  have replay : Replay s.rip (continuation s) s (fullTrace s) t :=
    (((((before.append stored).append inspected).append encoded).append finalized).append restored)
  have allowed : TraceGranted auth s (fullTrace s) :=
    grants_append (grants_append (grants_append (grants_append (grants_append
      (prepare_grants entry) storeSafe) (dispatch_grants entry)) encodeSafe) finishSafe) (restore_grants entry)
  refine ⟨t, _, ⟨⟨replay, returned, live⟩, rfl, allowed, ?_, finalSP, stable, kept, frame, ⟨_, ref, ?_⟩⟩⟩
  · have prologue : (prepareTrace s).length = 14 := rfl
    have written : ((storeTrace s).map adaptStore).length = 68 := rfl
    have epilogue : (restoreTrace s).length = 8 := rfl
    simp only [fullTrace, List.length_append, List.length_cons, List.length_nil, dispatchTrace, prologue, written, epilogue]
    omega
  · rw [refLen, mem]
    exact observed

theorem execution_of_completed (store : CheckedStore) (uint : CheckedUInt) (finish : CheckedFinish)
    (head : MsgFinish.X86_64.CheckedHeader) (copy : MsgFinish.X86_64.CheckedCopy) {auth : Authority} {s t : Cpu} {trace : List Access} (entry : Entry auth s) (done : completed s t trace) :
    Execution auth s t trace := by
  obtain ⟨other, events, checked⟩ := execute store uint finish head copy entry
  obtain ⟨rfl, rfl⟩ := checked.retires.1.first_unique done.1 checked.retires.2.1 done.2.1
  exact checked

end Discv5.RequestMessage.X86_64
