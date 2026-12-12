import Proofs.Discv5ShellSendX86_64MacOSBoundary
import Proofs.Discv5ShellSendX86_64MacOSReturn

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_word_unchanged)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

theorem native_return_slot {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s)
    (sp : v.regs.rsp = s.regs.rsp - 192)
    (pc : v.mem.readSize .q v.regs.rsp = s.rip + callOffset name + 6) :
    ReturnSlotPermitted g v := by
  have inStack : Linux.frame s.regs.rsp ∈ inputRegions s act ++
      [Linux.frame s.regs.rsp, errnoStorage api] := by simp
  have target : (Site.wrapper ⟨if name = .sendto then 30 else 33, by split <;> decide⟩).address s.rip =
      s.rip + callOffset name + 6 := by
    cases name <;> simp [Site.address, callOffset, eagerOffsets, BitVec.add_assoc]
  let site := Site.wrapper ⟨if name = .sendto then 30 else 33, by split <;> decide⟩
  have byte := entry.site_byte site 0 site.positive
  have execute := entry.codeGrant (wrapperCode s.rip) (by simp [textRegions]) _
    (by simpa only [BitVec.add_zero] using byte)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i fit
    rw [sp]
    apply entry.readGrant _ inStack
    simpa only [BitVec.add_zero] using stack_span entry (n := 192) (off := 0) (i := i) (by decide) (by omega)
  · rw [sp]
    apply (entry.readGrant _ inStack _ _).2
    simpa only [BitVec.add_zero] using stack_span entry (n := 192) (off := 0) (i := 8) (by decide) (by decide)
  · rw [pc, ← target]
    exact execute.1
  · rw [pc, ← target]
    exact execute.2

theorem native_errno_writes {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (c : Completion) : ErrnoWritePermitted api g c := by
  cases c with
  | accepted => trivial
  | rejected =>
    intro addr member i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · have data := entry.dataValid (errnoStorage api) (by simp [writableRegions])
      exact entry.writeGrant _ (.inr (.inr (.inl (offset_in data hi))))
    · have data := entry.dataValid (legacyErrnoStorage api) (by simp [writableRegions])
      exact entry.writeGrant _ (.inr (.inr (.inr (offset_in data hi))))

theorem send_reply_frame {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (stable : Frame api s v) (c : Completion) :
    Frame api s (api.sendReturn c v) := by
  cases c with
  | accepted => exact stable
  | rejected code =>
    intro a outside
    change ((v.mem.writeN api.legacyErrno (code.toBitVec.zeroExtend 64) 4).writeN
      api.threadErrno (code.toBitVec.zeroExtend 64) 4).read a = _
    rw [writeN_outside, writeN_outside, stable a outside]
    · intro i hi same
      exact outside (.inr (.inr (.inr (same ▸ offset_in
        (entry.dataValid (legacyErrnoStorage api) (by simp [writableRegions])) hi))))
    · intro i hi same
      exact outside (.inr (.inr (.inl (same ▸ offset_in
        (entry.dataValid (errnoStorage api) (by simp [writableRegions])) hi))))

theorem send_reply_reached {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (c : Completion)
    (live : v.ms = none) (pc : v.rip = api.sendto) (sp : v.regs.rsp = s.regs.rsp - 192)
    (ret : v.mem.readSize .q v.regs.rsp = s.rip + 117)
    (permitted : (arguments v).Permitted g) (descriptor : (asRequest v socket).descriptor = socket.descriptor)
    (valid : c.Valid .macos (asRequest v socket)) :
    Edge api g table socket s.rip (continuation s) .idle v [.send v.rip (arguments v) v.regs.rsp]
      [(asRequest v socket, c)] (Phase.reply c) (api.sendReturn c v) := by
  have away : v.rip ≠ continuation s := by
    rw [pc]
    intro same
    have distinct := entry.distinctReturns
    simp [same] at distinct
  have slot := native_return_slot entry (name := .sendto) sp (by simpa [callOffset, BitVec.add_assoc] using ret)
  exact .send away (.returns c pc live permitted slot (native_errno_writes entry c) entry.owns descriptor valid)

theorem event_store {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (phase : Phase)
    (live : v.ms = none) (stable : Frame api s v) (saved : Linux.Saved s v)
    (event : Linux.encodeEvent s v {}) (pc : v.rip = s.rip + 131)
    (pointer : v.regs.r12 = s.regs.rdx) :
    let w := Linux.storeError s v
    ∃ trace, Replay api g table socket s.rip (continuation s) phase v trace [] phase w ∧
      trace.length = 1 ∧ Frame api s w ∧ Linux.Saved s w ∧
      Linux.encodeEvent s w {error := UInt64.ofBitVec v.regs.r13} ∧
      w.rip = s.rip + 136 ∧ trace = storeTrace s := by
  let ea : Ea := {base := some .r12, disp := 16}
  have addr : ea.addr v (v.rip + 5#64) = s.regs.rdx + 16#64 := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, pointer]
  have exec : step ⟨.mov .q (.mem ea) (.reg .r13), 5⟩ v = Linux.storeError s v := by
    rw [step_mov_mem_reg .q ea .r13 live rfl, addr]
    simp [Linux.storeError, Cpu.getReg, Regs.get, Value.trunc_q]
  have write := entry.userStep stable (.wrapper ⟨34, by decide⟩) pc live exec phase
  have inEvent (i : Nat) (fit : i < 8) :
      (Linux.eventRegion s).Contains (s.regs.rdx + 16#64 + BitVec.ofNat 64 i) :=
    shift_span (entry.dataValid (Linux.eventRegion s) (by simp [writableRegions]))
      (off := 16) (width := 8) (by change 16 + 8 ≤ 24; decide) i fit
  refine ⟨_, .extend write (.empty _ _), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro a outside
    change (v.mem.writeN (s.regs.rdx + 16) v.regs.r13 8).read a = _
    rw [writeN_outside, stable a outside]
    intro i hi eq
    exact outside (.inr (.inl (eq ▸ inEvent i hi)))
  · intro i hi
    refine Eq.trans ?_ (saved i hi)
    apply read_word_unchanged
    intro j hj
    apply writeN_outside
    intro k hk eq
    have inFrame := spill_span entry (n := i + 1) (by omega) (by omega) hj
    exact stack_separate_event entry _ inFrame (eq ▸ inEvent k hk)
  · have preserve (n : Nat) (fit : n + 8 ≤ 16) :
        (Linux.storeError s v).mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) =
          v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) := by
      apply read_word_unchanged
      intro i hi
      apply writeN_outside
      intro j hj eq
      change s.regs.rdx + BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        s.regs.rdx + 16#64 + BitVec.ofNat 64 j at eq
      have offsets : BitVec.ofNat 64 (n + i) = BitVec.ofNat 64 (16 + j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
          show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add] at eq
        bv_omega
      change j < 8 at hj
      have values := congrArg BitVec.toNat offsets
      simp only [BitVec.toNat_ofNat] at values
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at values
      omega
    have size := preserve 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    exact ⟨size.trans event.1, (preserve 8 (by decide)).trans event.2.1,
      Discv5.Bucket.X86_64.read_write_word _ _ _⟩
  · change v.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · change [Observation.ordinary ⟨v.rip, 5, none, some (ea.addr v (v.rip + 5#64), 8)⟩] = _
    rw [addr, pc]
    rfl

theorem rejects_to_return {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (phase : Phase)
    (live : v.ms = none) (stable : Frame api s v) (saved : Linux.Saved s v)
    (event : Linux.encodeEvent s v {}) (pc : v.rip = s.rip + 131)
    (sp : v.regs.rsp = s.regs.rsp - 184) (pointer : v.regs.r12 = s.regs.rdx) :
    ∃ trace t, Replay api g table socket s.rip (continuation s) phase v trace [] phase t ∧
      trace.length = 10 ∧ Returned api s t ∧
      Linux.encodeEvent s t {error := UInt64.ofBitVec v.regs.r13} ∧ trace = storeTrace s ++ returnTailTrace s := by
  obtain ⟨store, writes, one, afterFrame, afterSaved, afterEvent, next, storeEq⟩ :=
    event_store entry phase live stable saved event pc pointer
  obtain ⟨tail, t, returns, length, sameMem, abi, tailEq⟩ :=
    tail_replay (v := Linux.storeError s v) entry phase live afterFrame sp next afterSaved
  refine ⟨store ++ tail, t, writes.append returns, by simp [one, length], abi, ?_, by rw [storeEq, tailEq]⟩
  exact Linux.event_copy _ sameMem afterEvent

theorem rejects_action_kind {api g table socket s kind}
    (entry : ScopedEntry api g table socket (.other kind) s) :
    ∃ trace t, Finished api g table socket s t trace [] ∧ trace.length = 26 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := 22} ∧
      trace = headTrace s ++ dispatchTrace s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨start, pre, startLength, head⟩ := preamble entry
  obtain ⟨test, discriminate, testLength, dispatchObserved⟩ := dispatch entry
  have actualKind : Linux.actionKind s = kind.toBitVec := entry.actionEncoded
  have notSend : Linux.actionKind s ≠ 1#64 := by
    rw [actualKind]
    intro equal
    exact entry.checkedAction (congrArg UInt64.ofBitVec equal)
  have pc : (startingBranch s).rip = s.rip + 131 := by
    simp [startingBranch, Cpu.setRip, notSend]
  obtain ⟨tail, t, returns, tailLength, abi, event, tailObserved⟩ := rejects_to_return entry .idle
    (v := startingBranch s) entry.live (event_frame entry 3 (by decide)) (initialized_saved entry 3 (by decide))
    (Linux.event_initialized s) pc rfl rfl
  exact ⟨(start ++ test) ++ tail, t, ⟨.idle, (pre.append discriminate).append returns, abi.pc⟩,
    by simp [startLength, testLength, tailLength], abi, event, by
      simp only [head, dispatchObserved, tailObserved, List.append_assoc]⟩

theorem rejects_address_family {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (invalid : (datagramLayout socket endpoint).length = 0) :
    ∃ trace t, Finished api g table socket s t trace [] ∧ trace.length ≤ 59 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := 47} ∧
      trace = destinationTrace s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨_, start, startLen, startObserved⟩ := preamble entry
  obtain ⟨_, kind, kindLen, kindObserved⟩ := dispatch entry
  obtain ⟨_, call, callLen, callObserved⟩ := walkToChild entry
  obtain ⟨child, _, childRun, childLen, prepared, atChildReturn, layout, _, childSaved, childEvent, childObserved⟩ := child_outcome entry
  obtain ⟨_, family, familyLen, familyObserved⟩ := destination_step entry prepared atChildReturn
  have zero : child.regs.rax = 0#64 := by rw [layout, invalid]
  have pc : (routeDestination child).rip = s.rip + 131 := by
    simp [routeDestination, testDestination, setFamilyError, Cpu.setRip, zero, atChildReturn, BitVec.add_assoc]
  obtain ⟨_, t, returns, tailLen, abi, event, tailObserved⟩ := rejects_to_return entry .idle
    (v := routeDestination child) prepared.live prepared.frame childSaved childEvent pc prepared.stack prepared.event
  have full := start.append (kind.append (call.append ((Replay.extend childRun (.empty _ _)).append
    (family.append returns))))
  refine ⟨_, t, ⟨.idle, full, abi.pc⟩, ?_, abi, event, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_nil]
    omega
  · simp only [destinationTrace, startObserved, kindObserved, callObserved, childObserved,
      familyObserved, tailObserved, List.append_nil, List.append_assoc]

def testReply (v : Cpu) : Cpu :=
  {v with flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
          oracle := {v.oracle with cursor := v.oracle.cursor + 1}
          rip := v.rip + 3}

def branchReply (v : Cpu) : Cpu :=
  (testReply v).setRip (v.rip + (if v.regs.rax.msb then 5 else 19))

theorem reply_replay {api g table socket act s v} (entry : ScopedEntry api g table socket act s)
    (phase : Phase) (stable : Frame api s v) (live : v.ms = none) (pc : v.rip = s.rip + 117) :
    ∃ trace, Replay api g table socket s.rip (continuation s) phase v trace [] phase (branchReply v) ∧
      trace.length = 2 ∧ trace = replyTestTrace s := by
  have execTest : step (siteInstr ⟨30, by decide⟩) v = testReply v := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ v = _
    rw [step_test_reg_reg .q .rax .rax live]
    simp [testReply, Cpu.getReg, Regs.get, Value.trunc_q]
  have can : canonical (v.rip + 19#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact entry.siteCanonical (.wrapper ⟨35, by decide⟩)
  have execBranch : step (siteInstr ⟨31, by decide⟩) (testReply v) = branchReply v := by
    change step ⟨.jcc .ns 14, 2⟩ (testReply v) = _
    have testLive : (testReply v).ms = none := live
    rw [step_jcc _ _ testLive (fun _ => by
      change canonical (v.rip + 3#64 + 2#64 + 14#64) = true
      simpa only [BitVec.add_assoc] using can)]
    have testSign : Cc.ns.eval (testReply v).flags = !v.regs.rax.msb := by
      simp [testReply, Flags.logic, Flags.fromResult, Cc.eval, Value.msb]
      rfl
    rw [testSign]
    cases sign : v.regs.rax.msb <;> simp [branchReply, testReply, Cpu.setRip, sign, BitVec.add_assoc]
  have nextPC : (testReply v).rip = (Site.wrapper ⟨31, by decide⟩).address s.rip := by
    change v.rip + 3#64 = s.rip + 120#64
    rw [pc, BitVec.add_assoc]
    rfl
  have test := entry.userStep stable (.wrapper ⟨30, by decide⟩) pc live execTest phase
  have branch := entry.userStep (t := testReply v) stable (.wrapper ⟨31, by decide⟩) nextPC live execBranch phase
  refine ⟨_, .extend test (.extend branch (.empty _ _)), rfl, ?_⟩
  change [Observation.ordinary ⟨v.rip, 3, none, none⟩, Observation.ordinary ⟨(testReply v).rip, 2, none, none⟩] = _
  rw [pc, nextPC]
  rfl

theorem native_sp_back {s v : Cpu} (sp : v.regs.rsp = s.regs.rsp - 192) :
    v.regs.rsp + 8 = s.regs.rsp - 184 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def observedSend (api : APIs) (s : Cpu) (socket : Socket) (endpoint : Discv5.ShellSockaddr.UDPEndpoint)
    (payloadLength : Nat) : List Observation :=
  sendPrefixTrace s ++ [.send api.sendto (issuedArguments s socket endpoint payloadLength) (s.regs.rsp - 192)]

theorem accepts_to_return {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) (count : Nat) (countFit : count ≤ payload.length) :
    let request : Request := ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
    ∃ trace t, Finished api g table socket s t trace [(request, .accepted count)] ∧ trace.length ≤ 69 ∧
      Returned api s t ∧ Linux.encodeEvent s t {} ∧
      trace = observedSend api s socket endpoint payload.length ++ replyTestTrace s ++ returnTailTrace s := by
  obtain ⟨_, native, before, len, atSend, live, sp, ret, args, stable, requested, saved, event, _, callsObserved, argsObserved⟩ :=
    native_reachable entry nonempty
  have desc : (asRequest native socket).descriptor = socket.descriptor := by rw [requested]
  have valid : (Completion.accepted count).Valid .macos (asRequest native socket) := requested.symm ▸ countFit
  have send := send_reply_reached entry (.accepted count) live atSend sp ret args desc valid
  let after := api.sendReturn (.accepted count) native
  have testPC : after.rip = s.rip + 117 := ret
  have sign : after.regs.rax.msb = false := reply_sign _ _ valid (by
    rw [requested]
    exact entry.checkedAction.2)
  obtain ⟨_, branch, branchLen, branchObserved⟩ := reply_replay entry .accepted (v := after) stable live testPC
  have pc : (branchReply after).rip = s.rip + 136 := by
    change after.rip + (if after.regs.rax.msb then 5 else 19) = _
    rw [testPC, sign]
    change s.rip + 117#64 + 19#64 = s.rip + 136#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨_, t, back, backLen, same, abi, backObserved⟩ :=
    tail_replay (v := branchReply after) entry .accepted live stable (native_sp_back sp) pc saved
  have full := before.append (.extend send (branch.append back))
  rw [requested] at full
  refine ⟨_, t, ⟨.accepted, full, abi.pc⟩, ?_, abi, Linux.event_copy {} same event, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [observedSend, callsObserved, argsObserved, atSend, sp, branchObserved, backObserved,
      List.append_assoc, List.cons_append]

end Discv5.ShellSend.X86_64.MacOS
