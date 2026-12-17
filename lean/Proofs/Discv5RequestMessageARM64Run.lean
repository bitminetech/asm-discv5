import Proofs.Discv5RequestMessageARM64Grants

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 14000

theorem Replay.first_unique {base stop : Address} {s a b : State} {x y : List Access}
    (left : Replay base stop s x a) (right : Replay base stop s y b)
    (ra : a.pc = stop) (rb : b.pc = stop) : a = b ∧ x = y := by
  induction left generalizing b y with
  | done =>
    cases right with
    | done => exact ⟨rfl, rfl⟩
    | next _ outside _ _ => exact (outside ra).elim
  | next _ outside fetch _ ih =>
    cases right with
    | done => exact (outside rb).elim
    | next _ _ other rest =>
      cases Option.some.inj (fetch.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih rest ra rb
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false in
theorem first_native_unique {base stop : Address} {s a b : State}
    (left : StepsUntil (program base) (fun u => u.pc = stop) s a)
    (right : StepsUntil (program base) (fun u => u.pc = stop) s b)
    (ar : a.pc = stop) (br : b.pc = stop) : a = b := by
  induction left generalizing b with
  | refl =>
    cases right with
    | refl => rfl
    | step outside _ _ => exact False.elim (outside ar)
  | step outside first _ ih =>
    cases right with
    | refl => exact False.elim (outside br)
    | step _ second rest =>
      have agree {x y z : State} (lhs : Step (program base) x y) (rhs : Step (program base) x z) :
          y = z := by
        have noHooks (addr : Address) : (program base).externAt? addr = none := rfl
        cases lhs <;> cases rhs <;> simp_all [noHooks]
      cases agree first second
      exact ih rest ar br

def fullTrace (s : State) : List Access :=
  ((((((prepareTrace s ++ (plain s.pc 16 :: (storeTrace s).map adaptStore)) ++ dispatchTrace s) ++
     encodeTrace s) ++ [plain s.pc 47]) ++ (plain s.pc 48 :: MsgFinish.ARM64.fullTrace (finalizationState s))) ++ finishTrace s)

structure Execution (s t : State) (trace : List Access) : Prop where
  retires : completed s t trace
  observed : trace = fullTrace s
  allowed : TraceGranted s trace
  bound : trace.length ≤ 6800
  stack : t.sp = s.sp
  ambient : ambient t = ambient s
  preserved : Nonvolatile s t
  reserved : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  frame : MemFrame s t.mem
  result : ∃ bytes, reference (requestIdValue s) (requestType s) (sequence s) (distances s) = .ok bytes ∧
    Discv5.Copy.ARM64.readBytes t.mem (destination s) bytes.length = bytes

theorem execute (store : CheckedStore) (uint : CheckedUInt) (finishMsg : CheckedFinish)
    (head : MsgFinish.ARM64.CheckedHeader) (copy : MsgFinish.ARM64.CheckedCopy) {s : State} (entry : Entry s) :
    ∃ t trace, Execution s t trace := by
  obtain ⟨a, before, ready⟩ := prepare entry
  obtain ⟨b, _, _, stored, storeDone, storeSafe⟩ := call_store store entry ready
  obtain ⟨c, inspected, choose⟩ := dispatch entry storeDone
  have path : ∃ d, Replay s.pc (returnPC s) c (encodeTrace s) d ∧ FinishArgs s d ∧
      (encodeTrace s).length ≤ 177 ∧ TraceGranted s (encodeTrace s) := by
    by_cases ping : requestType s = 1#8
    · rw [if_pos ping] at choose
      obtain ⟨d, encoded, args, bound, safe⟩ := ping_path uint entry ping choose
      simp only [encodeTrace, if_pos ping]
      refine ⟨d, encoded, args, ?_, safe⟩
      simp only [pingTrace, List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    · rw [if_neg ping] at choose
      simpa only [encodeTrace, if_neg ping] using findnode_path uint entry ping choose
  obtain ⟨d, encoded, args, encodeBound, encodeSafe⟩ := path
  obtain ⟨e, move, finishArgs⟩ := prepare_finish entry args
  obtain ⟨f, trace, finishEntry, _, finalized, cursor, observed, finishBound, finishExact, finishSafe⟩ :=
    call_finish finishMsg head copy entry finishArgs
  obtain ⟨t, restored, done, _⟩ := finish entry cursor
  have fIn := finish_child_payload entry finishArgs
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
  have refLen : (MsgFinish.reference (messageType (requestType s)) (payloadBytes s)).length =
      (MsgFinish.ARM64.output (finishChild s.pc e)).size := by
    have known := MsgFinish.ARM64.encoded_size (finishChild s.pc e)
    unfold MsgFinish.ARM64.encoded at known
    have type : MsgFinish.ARM64.kind (finishChild s.pc e) = messageType (requestType s) := finishArgs.tag
    rw [type, fIn.2.2.2] at known
    exact known
  rw [finishExact] at finalized finishBound finishSafe
  have fetched : Replay s.pc (returnPC s) s (fullTrace s) t := ((((((before.append stored).append inspected).append encoded).append move).append finalized).append restored)
  have allowed : TraceGranted s (fullTrace s) :=
    grants_append (grants_append (grants_append (grants_append (grants_append
      (grants_append (prepare_grants entry) storeSafe) (dispatch_grants entry)) encodeSafe)
      (grants_cons (grant_plain entry 47) (grants_nil _))) finishSafe) (restore_grants entry)
  refine ⟨t, _, ⟨⟨fetched, done.returnPC, done.live⟩, rfl, allowed, ?_, done.stack, done.preserved.ambient,
    done.registers, done.preserved.registers 18 (by decide), done.contents.symm ▸ cursor.memoryFrame, ⟨_, ref, ?_⟩⟩⟩
  · have p : (prepareTrace s).length = 16 := rfl
    have q : ((storeTrace s).map adaptStore).length = 43 := rfl
    have z : (finishTrace s).length = 7 := rfl
    simp only [fullTrace, List.length_append, List.length_cons, List.length_nil, dispatchTrace, p, q, z]
    omega
  · rw [refLen, done.contents]
    exact observed

theorem execution_of_completed (store : CheckedStore) (uint : CheckedUInt) (finishMsg : CheckedFinish)
    (head : MsgFinish.ARM64.CheckedHeader) (copy : MsgFinish.ARM64.CheckedCopy) {s t : State} {trace : List Access}
    (entry : Entry s) (finished : completed s t trace) : Execution s t trace := by
  obtain ⟨witness, events, checked⟩ := execute store uint finishMsg head copy entry
  obtain ⟨rfl, rfl⟩ := checked.retires.1.first_unique finished.1 checked.retires.2.1 finished.2.1
  exact checked

end Discv5.RequestMessage.ARM64
