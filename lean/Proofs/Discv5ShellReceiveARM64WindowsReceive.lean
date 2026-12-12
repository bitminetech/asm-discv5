import Proofs.Discv5ShellReceiveARM64WindowsPoll

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → Reg := .gpr

private def set32 (s : State) (dst : Reg) (value : BitVec 16) : State :=
  (s.writeReg32 dst (value.zeroExtend 32)).advancePC

private theorem set32_step {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (dst : Reg) (value : BitVec 16)
    (decoded : decode words[slot.val] = some (.moveWide .W32 .MOVZ dst value 0)) :
    ∃ trace, Replay api owner socket s none trace [] (set32 s dst value) none ∧ trace.length = 1 := by
  have eval : (program owner.pc).evalInst (.moveWide .W32 .MOVZ dst value 0) s = set32 s dst value := by
    simp [set32, Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg32, State.writeReg]
  exact arithmetic_step entry frame live slot pc decoded (by constructor <;> simp [observe]) eval

private def addTo (s : State) (dst src : Reg) (offset : BitVec 12) : State :=
  (s.writeReg64 dst (s.readReg64 src + offset.zeroExtend 64)).advancePC

private theorem add_to_step {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (dst src : Reg) (offset : BitVec 12)
    (decoded : decode words[slot.val] = some (.addSubImm .W64 .ADD dst src offset false)) :
    ∃ trace, Replay api owner socket s none trace [] (addTo s dst src offset) none ∧ trace.length = 1 := by
  exact arithmetic_step entry frame live slot pc decoded (by constructor <;> simp [observe])
    (Discv5.Bucket.ARM64.add_imm owner.pc s dst src offset)

private def sizeLoaded (s : State) : State := set32 s (r 9) 128
private def sizeStored (s : State) : State :=
  let a := sizeLoaded s
  (a.setMem (a.mem.write32 (a.sp + 128) (a.readReg32 (r 9)))).advancePC
private def descriptorLoaded (socket : Socket) (s : State) : State :=
  ((sizeStored s).writeReg64 .x0 socket.descriptor.toBitVec).advancePC
private def payloadPointed (socket : Socket) (s : State) : State :=
  addTo (descriptorLoaded socket s) .x1 (r 21) 56
private def capacitySet (socket : Socket) (s : State) : State :=
  set32 (payloadPointed socket s) .x2 1280
private def flagsSet (socket : Socket) (s : State) : State :=
  set32 (capacitySet socket s) (r 3) 0
private def senderPointed (socket : Socket) (s : State) : State :=
  addTo (flagsSet socket s) (r 4) .sp 0
def receiveSetup (socket : Socket) (s : State) : State :=
  addTo (senderPointed socket s) (r 5) .sp 128

theorem receive_setup {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨28, by decide⟩)
    (eventPtr : s.readReg64 (r 21) = (event owner).base) :
    let t := receiveSetup socket s
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 8 ∧
      Frame owner t ∧ t.status = .Running ∧ t.sp = localBase owner ∧ t.pc = pcAt owner.pc ⟨36, by decide⟩ ∧
      t.readReg64 .x0 = socket.descriptor.toBitVec ∧ t.readReg64 .x1 = (event owner).base + 56 ∧
      t.readReg64 .x2 = 1280 ∧ t.readReg64 (r 3) = 0 ∧ t.readReg64 (r 4) = localBase owner ∧
      t.readReg64 (r 5) = localBase owner + 128 ∧ t.mem = s.mem.write32 (localBase owner + 128) 128 := by
  let a := sizeLoaded s
  let b := sizeStored s
  let c := descriptorLoaded socket s
  let d := payloadPointed socket s
  let e := capacitySet socket s
  let f := flagsSet socket s
  let h := senderPointed socket s
  let t := receiveSetup socket s
  have advance (p : Address) (i : Nat) (fit : i + 1 < words.length) :
      pcAt p ⟨i, by omega⟩ + 4#64 = pcAt p ⟨i+1, fit⟩ := by
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have aPC : a.pc = pcAt owner.pc ⟨29, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    exact advance owner.pc 28 (by decide)
  have bPC : b.pc = pcAt owner.pc ⟨30, by decide⟩ := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact advance owner.pc 29 (by decide)
  have cPC : c.pc = pcAt owner.pc ⟨31, by decide⟩ := by
    change b.pc + 4#64 = _
    rw [bPC]
    exact advance owner.pc 30 (by decide)
  have dPC : d.pc = pcAt owner.pc ⟨32, by decide⟩ := by
    change c.pc + 4#64 = _
    rw [cPC]
    exact advance owner.pc 31 (by decide)
  have ePC : e.pc = pcAt owner.pc ⟨33, by decide⟩ := by
    change d.pc + 4#64 = _
    rw [dPC]
    exact advance owner.pc 32 (by decide)
  have fPC : f.pc = pcAt owner.pc ⟨34, by decide⟩ := by
    change e.pc + 4#64 = _
    rw [ePC]
    exact advance owner.pc 33 (by decide)
  have hPC : h.pc = pcAt owner.pc ⟨35, by decide⟩ := by
    change f.pc + 4#64 = _
    rw [fPC]
    exact advance owner.pc 34 (by decide)
  have tPC : t.pc = pcAt owner.pc ⟨36, by decide⟩ := by
    change h.pc + 4#64 = _
    rw [hPC]
    exact advance owner.pc 35 (by decide)
  obtain ⟨_, sa, la⟩ := set32_step entry stable live ⟨28, by decide⟩ pc (r 9) 128 (by decide +kernel)
  obtain ⟨_, sb, lb, frameB⟩ :=
    store_local32 (s := a) entry stable live ⟨29, by decide⟩ aPC sp 9 128 (by decide) (by decide +kernel)
  obtain ⟨_, sc, lc⟩ :=
    read_descriptor (s := b) entry frameB live ⟨30, by decide⟩ bPC src 0 (by decide +kernel)
  obtain ⟨_, sd, ld⟩ :=
    add_to_step (s := c) entry frameB live ⟨31, by decide⟩ cPC .x1 (r 21) 56 (by decide +kernel)
  obtain ⟨_, se, le⟩ :=
    set32_step (s := d) entry frameB live ⟨32, by decide⟩ dPC .x2 1280 (by decide +kernel)
  obtain ⟨_, sf, lf⟩ :=
    set32_step (s := e) entry frameB live ⟨33, by decide⟩ ePC (r 3) 0 (by decide +kernel)
  obtain ⟨_, sh, lh⟩ :=
    add_to_step (s := f) entry frameB live ⟨34, by decide⟩ fPC (r 4) .sp 0 (by decide +kernel)
  obtain ⟨_, st, lt⟩ :=
    add_to_step (s := h) entry frameB live ⟨35, by decide⟩ hPC (r 5) .sp 128 (by decide +kernel)
  have run := ((((((sa.append sb).append sc).append sd).append se).append sf).append sh).append st
  have payload : t.readReg64 .x1 = (event owner).base + 56 := by
    change s.readReg64 (r 21) + 56 = _
    rw [eventPtr]
  have sender : t.readReg64 (r 4) = localBase owner := by
    change s.sp + 0#64 = _
    rw [BitVec.add_zero, sp]
  have length : t.readReg64 (r 5) = localBase owner + 128 := by
    change s.sp + 128 = _
    rw [sp]
  have stored : t.mem = s.mem.write32 (localBase owner + 128) 128 := by
    change s.mem.write32 (s.sp + 128) 128 = _
    rw [sp]
  exact ⟨_, run, by simp [la, lb, lc, ld, le, lf, lh, lt], frameB, live, sp, tPC,
    rfl, payload, rfl, rfl, sender, length, stored⟩

def receiveAPIState (api : APIs) (socket : Socket) (owner s : State) : State :=
  Winsock.receive.apiState owner (Winsock.receive.enterThunk owner (receiveSetup socket s)) api

private theorem read_sender_capacity (m : Memory) (p : Address) :
    (m.write32 p 128).read32 p = 128 := by
  simp [Memory.read32, Memory.read16, Memory.read8, Memory.write32, Memory.write16, Memory.write8, BitVec.add_assoc]

theorem receive_enter {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨28, by decide⟩)
    (eventPtr : s.readReg64 (r 21) = (event owner).base) :
    let t := receiveAPIState api socket owner s
    let args := receiveCall t
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 12 ∧
      Frame owner t ∧ t.status = .Running ∧ t.sp = localBase owner ∧ t.pc = api.receive ∧
      resume t = pcAt owner.pc ⟨37, by decide⟩ ∧
      args.arguments socket ∧ receiveLoan owner t ∧ args.payload = (event owner).base + 56 ∧
      args.sender = localBase owner ∧ args.senderLength = localBase owner + 128 ∧
      t.mem = s.mem.write32 (localBase owner + 128) 128 := by
  let setup := receiveSetup socket s
  let t := receiveAPIState api socket owner s
  obtain ⟨a, ra, la, frameA, liveA, spA, pcA, fd, payload, capacity, flags, sender, addr, mem⟩ :=
    receive_setup entry stable live sp src pc eventPtr
  obtain ⟨b, rb, lb, liveB, pcB, lrB, spB, frameB⟩ :=
    winsock_call (pending := none) (s := setup) entry frameA .receive liveA pcA
  have payloadArg : (receiveCall t).payload = (event owner).base + 56 := payload
  have senderArg : (receiveCall t).sender = localBase owner := sender
  have addrArg : (receiveCall t).senderLength = localBase owner + 128 := addr
  have memArg : t.mem = s.mem.write32 (localBase owner + 128) 128 := mem
  have senderCapacityArg : (receiveCall t).senderCapacity.toNat = senderCapacity := by
    change (t.mem.read32 (receiveCall t).senderLength).toNat = _
    rw [addrArg, memArg, read_sender_capacity]
    rfl
  have descriptorArg : (receiveCall t).descriptor = socket.descriptor.toBitVec := fd
  have capArg : (receiveCall t).capacity.toNat = packetCapacity := by
    change ((setup.readReg64 .x2).truncate 32).toNat = _
    rw [capacity]
    rfl
  have flagsArg : (receiveCall t).flags = 0 := by
    change (setup.readReg64 (r 3)).truncate 32 = _
    rw [flags]
    rfl
  have loan : receiveLoan owner t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [payloadArg]
      exact event_writes entry frameB 56 packetCapacity (by decide)
    · rw [senderArg]
      have x := local_writes entry frameB 0 senderCapacity (by decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using x
    · rw [addrArg]
      exact local_reads entry frameB 128 4 (by decide)
    · rw [addrArg]
      exact local_writes entry frameB 128 4 (by decide)
  exact ⟨a ++ b, ra.append rb, by simp [la, lb], frameB, liveB, spB.trans spA, pcB, lrB,
    ⟨descriptorArg, capArg, flagsArg, senderCapacityArg⟩, loan, payloadArg, senderArg, addrArg, memArg⟩

private theorem payload_offsets {socket : Socket} (c : ReceiveCompletion socket) (pair : Nat × UInt8)
    (listed : pair ∈ c.payloadPatches) : pair.1 < packetCapacity := by
  cases reply : c.reply with
  | transferred data | oversized data =>
    simp only [ReceiveCompletion.payloadPatches, reply, List.mem_map] at listed
    obtain ⟨item, member, rfl⟩ := listed
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx member) (List.length_take_le _ _)
  | failed error patches =>
    simp only [ReceiveCompletion.payloadPatches, reply, List.mem_map] at listed
    obtain ⟨item, _, rfl⟩ := listed
    exact item.1.isLt

private theorem patch_frame {owner s : State} (stable : Frame owner s) (addr : Address)
    (patches : List (Nat × UInt8))
    (owned : ∀ pair ∈ patches, ∃ region ∈ ownerWrites owner, region.Contains (addr + BitVec.ofNat 64 pair.1)) :
    Frame owner (s.setMem (writeBytes s.mem addr patches)) := by
  induction patches generalizing s with
  | nil => exact stable
  | cons p rest ih =>
    have first := frame_write8 stable (addr + BitVec.ofNat 64 p.1) p.2.toBitVec (by
      intro j hj
      have z : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owned p (by simp))
    have next := ih first (fun pair listed => owned pair (by simp [listed]))
    exact frame_same_memory rfl next

private theorem patch_keeps (m : Memory) (addr a : Address) (patches : List (Nat × UInt8))
    (apart : ∀ pair ∈ patches, a ≠ addr + BitVec.ofNat 64 pair.1) :
    (writeBytes m addr patches).cells a = m.cells a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p rest ih =>
    change (writeBytes (m.write8 (addr + BitVec.ofNat 64 p.1) p.2.toBitVec) addr rest).cells a = _
    rw [ih _ (fun pair listed => apart pair (by simp [listed]))]
    exact Discv5.Model.NodeRemove.ARM64.write8_cell_other _ _ _ _ (apart p (by simp))

private theorem receive_frame {owner call : State} {socket : Socket}
    (frame : Frame owner call) (grants : receiveLoan owner call) (completion : ReceiveCompletion socket) :
    Frame owner (call.setMem (receiveMemory completion call)) := by
  let arg := receiveCall call
  let data := writeBytes call.mem arg.payload completion.payloadPatches
  let m := writeBytes data arg.sender (completion.senderPatches.map fun (i,b) => (i.val,b))
  have dataFrame : Frame owner (call.setMem data) := patch_frame frame _ _ (fun pair listed =>
    grants.1.1 pair.1 (payload_offsets completion pair listed))
  have senderFrame : Frame owner (call.setMem m) := by
    apply frame_same_memory (s := (call.setMem data).setMem m) rfl
    apply patch_frame dataFrame
    intro pair member
    obtain ⟨item, _, rfl⟩ := List.mem_map.mp member
    exact grants.2.1.1 item.1.val item.1.isLt
  cases len : completion.senderLength with
  | none =>
    exact frame_same_memory (by simp [receiveMemory, len, m, data, arg, State.setMem]) senderFrame
  | some size =>
    exact frame_same_memory (by simp [receiveMemory, len, m, data, arg, State.setMem])
      (write32_frame senderFrame arg.senderLength size grants.2.2.2.1)

private theorem receive_preserves_saved {api table socket deadline owner s call}
    (entry : Entry api table socket deadline owner) (saved : SavedRegisters owner s)
    (setup : call.mem = s.mem.write32 (localBase owner + 128) 128)
    (payload : (receiveCall call).payload = (event owner).base + 56)
    (sender : (receiveCall call).sender = localBase owner)
    (length : (receiveCall call).senderLength = localBase owner + 128)
    (completion : ReceiveCompletion socket) :
    SavedRegisters owner (call.setMem (receiveMemory completion call)) := by
  have keep (off : Nat) (fit : off + 8 ≤ 64) :
      (receiveMemory completion call).read64 (savedBase owner + BitVec.ofNat 64 off) =
        s.mem.read64 (savedBase owner + BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j jf
    let a := savedBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have apart (offset i : Nat) (range : offset + i < 160) :
        a ≠ localBase owner + BitVec.ofNat 64 offset + BitVec.ofNat 64 i :=
      saved_after_local owner range (by omega)
    have frameRegion : (stack owner).Contains a := by
      have base : savedBase owner = (stack owner).base + BitVec.ofNat 64 240 := by
        simp only [savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      unfold a
      rw [base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact Discv5.Bucket.ARM64.offset_in (entry.regionsValid _ (by simp [ownerWrites])) (by change _ < 304; omega)
    have payloadApart (pair : Nat × UInt8) (listed : pair ∈ completion.payloadPatches) :
        a ≠ (receiveCall call).payload + BitVec.ofNat 64 pair.1 := by
      rw [payload]
      intro same
      exact entry.separate _ frameRegion
        (same ▸ event_contains entry 56 packetCapacity (by decide) (payload_offsets completion pair listed))
    have senderApart (pair : Nat × UInt8)
        (listed : pair ∈ completion.senderPatches.map (fun (i,b) => (i.val,b))) :
        a ≠ (receiveCall call).sender + BitVec.ofNat 64 pair.1 := by
      obtain ⟨item, _, rfl⟩ := List.mem_map.mp listed
      rw [sender]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        apart 0 item.1.val (by have := item.1.isLt; change item.1.val < 128 at this; omega)
    have preservesLength (mem : Memory) (value : BitVec 32) :
        (mem.write32 (localBase owner + 128) value).cells a = mem.cells a := by
      rw [Discv5.ENREndpoint.ARM64.write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
      rintro ⟨i, inside, same⟩
      have b : i < 4 := by simpa [Discv5.ENREndpoint.ARM64.word32Bytes] using inside
      exact apart 128 i (by omega) same
    let data := writeBytes call.mem (receiveCall call).payload completion.payloadPatches
    let senderMem := writeBytes data (receiveCall call).sender
      (completion.senderPatches.map fun (i,b) => (i.val,b))
    have noWrites : senderMem.cells a = call.mem.cells a :=
      (patch_keeps _ _ a _ senderApart).trans (patch_keeps _ _ a _ payloadApart)
    have ret : (receiveMemory completion call).cells a = call.mem.cells a := by
      change (completion.senderLength.elim senderMem (fun len => senderMem.write32 (receiveCall call).senderLength len)).cells a = _
      cases len : completion.senderLength with
      | none => exact noWrites
      | some n =>
        change (senderMem.write32 (receiveCall call).senderLength n).cells a = _
        rw [length, preservesLength]
        exact noWrites
    change (receiveMemory completion call).cells a = s.mem.cells a
    rw [ret, setup, preservesLength]
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56⟩ := saved
  have first : (receiveMemory completion call).read64 (savedBase owner) = s.mem.read64 (savedBase owner) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keep 0 (by decide)
  exact ⟨first.trans h0, (keep 8 (by decide)).trans h8, (keep 16 (by decide)).trans h16,
    (keep 24 (by decide)).trans h24, (keep 32 (by decide)).trans h32, (keep 40 (by decide)).trans h40,
    (keep 48 (by decide)).trans h48, (keep 56 (by decide)).trans h56⟩

theorem receive_native_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner) (saved : SavedRegisters owner s)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨28, by decide⟩)
    (eventPtr : s.readReg64 (r 21) = (event owner).base) (registers : Completion)
    (completion : ReceiveCompletion socket)
    (senderValid : receiveSenderValid (receiveAPIState api socket owner s) completion) :
    let call := receiveAPIState api socket owner s
    let t := nativeReturn registers completion.status (receiveMemory completion call) call
    ∃ trace, Replay api owner socket s none trace [.receive (receiveCall call) completion registers] t completion.lastError ∧
      trace.length = 13 ∧ t.status = .Running ∧ t.pc = pcAt owner.pc ⟨37, by decide⟩ ∧ t.sp = localBase owner ∧
      (t.readReg64 .x0).truncate 32 = completion.status ∧ Frame owner t ∧ SavedRegisters owner t ∧
      t.readReg64 (r 21) = (event owner).base := by
  let call := receiveAPIState api socket owner s
  let t := nativeReturn registers completion.status (receiveMemory completion call) call
  obtain ⟨_, setup, len, frame, running, stack, atAPI, link, args, grants, payload, sender, length, memory⟩ :=
    receive_enter entry stable live sp src pc eventPtr
  have step : Replay api owner socket call none
    [.receive call.pc (receiveCall call) completion.publicPayloadOffsets (completion.senderPatches.map fun (i, _) => i.val)]
    [.receive (receiveCall call) completion registers] t completion.lastError :=
    .receive registers completion running atAPI link stack args grants senderValid (.done _ _)
  have result : (t.readReg64 .x0).truncate 32 = completion.status := by
    change ((registers.scratch 0).extractLsb' 32 32 ++ completion.status).truncate 32 = _
    generalize (registers.scratch 0).extractLsb' 32 32 = hi
    generalize completion.status = lo
    bv_decide
  have framed : Frame owner t := frame_same_memory rfl (receive_frame frame grants completion)
  have preserved : SavedRegisters owner t :=
    receive_preserves_saved entry saved memory payload sender length completion
  exact ⟨_, setup.append step, by simp [len], running, link, stack, result, framed, preserved, eventPtr⟩

private def jumpReceiveFailure : Instr := .bCond .EQ 108
private def saveReceivedLength : Instr := .logicalShift .W32 .ORR (r 22) .xzr .x0 .LSL 0

theorem dispatch_receive {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨37, by decide⟩)
    (c : ReceiveCompletion socket) (status : (s.readReg64 .x0).truncate 32 = c.status) :
    ∃ (out : State) (trace : List Trace),
      Replay api owner socket s c.lastError trace [] out c.lastError ∧
      out.pc = pcAt owner.pc (if c.status = -1 then ⟨65, by decide⟩ else ⟨40, by decide⟩) ∧
      trace.length = (if c.status = -1 then 2 else 3) ∧ out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 (r 21) = s.readReg64 (r 21) ∧ out.mem = s.mem ∧
      (c.status ≠ -1 → out.readReg64 (r 22) = c.status.zeroExtend 64) := by
  let a := (s.setPState (AddWithCarry32 (s.readReg32 .x0) 1 false).2).advancePC
  let b := if c.status = -1 then a.setPC (a.pc + 108) else a.advancePC
  let t := (b.writeReg64 (r 22) (c.status.zeroExtend 64)).advancePC
  have atCmp : a.pc = pcAt owner.pc ⟨38, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have test : ConditionHolds .EQ a.pstate = (c.status == -1) := by
    change ConditionHolds .EQ (AddWithCarry32 (s.readReg32 .x0) 1 false).2 = _
    rw [compare_failure_taken, show s.readReg32 .x0 = c.status from status]
  have branch : (program owner.pc).evalInst jumpReceiveFailure a = b := by
    change (if ConditionHolds .EQ a.pstate then a.setPC (a.pc + 108) else a.advancePC) = _
    rw [test]
    simp [b]
  have compare := branch_step entry stable ⟨37, by decide⟩ live pc compareFailure
    (by decide +kernel) c.lastError rfl rfl (compare_failure_effect _ _)
  have choose := branch_step (s := a) entry stable ⟨38, by decide⟩ live atCmp jumpReceiveFailure
    (by decide +kernel) c.lastError rfl rfl branch
  by_cases failed : c.status = -1
  · have same : b = a.setPC (a.pc + 108) := if_pos failed
    have atFail : b.pc = pcAt owner.pc ⟨65, by decide⟩ := by
      rw [same]
      change a.pc + 108#64 = _
      rw [atCmp]
      simp [pcAt, BitVec.add_assoc]
    refine ⟨b, _, compare.append choose, by rwa [if_pos failed],
      by simp only [List.length_append, List.length_cons, List.length_nil, if_pos failed],
      ?_, ?_, ?_, ?_, fun h => False.elim (h failed)⟩
    · rw [same]; exact live
    · rw [same] <;> rfl
    · rw [same] <;> rfl
    · rw [same] <;> rfl
  · have same : b = a.advancePC := if_neg failed
    have nextPC : b.pc = pcAt owner.pc ⟨39, by decide⟩ := by
      rw [same]
      change a.pc + 4#64 = _
      rw [atCmp]
      simp [pcAt, BitVec.add_assoc]
    have bLive : b.status = .Running := by rw [same]; exact live
    have bFrame : Frame owner b := by rw [same]; exact stable
    have bStatus : (b.readReg64 .x0).truncate 32 = c.status := by rw [same]; exact status
    have storeEffect (u : State) :
        (program owner.pc).evalInst saveReceivedLength u =
          (u.writeReg64 (r 22) (((u.readReg64 .x0).truncate 32).zeroExtend 64)).advancePC := by
      simp [saveReceivedLength, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
        RegFile.write, State.advancePC]
    have store : (program owner.pc).evalInst saveReceivedLength b = t := by rw [storeEffect, bStatus]
    have save := branch_step entry bFrame ⟨39, by decide⟩ bLive nextPC saveReceivedLength
      (by decide +kernel) c.lastError rfl rfl store
    have tPC : t.pc = pcAt owner.pc ⟨40, by decide⟩ := by
      change b.pc + 4#64 = _
      rw [nextPC]
      simp [pcAt, BitVec.add_assoc]
    exact ⟨t, _, (compare.append choose).append save, by rwa [if_neg failed],
      by simp only [List.length_append, List.length_cons, List.length_nil, if_neg failed],
      bLive, by rw [show t.sp = b.sp from rfl, same] <;> rfl,
      by rw [show t.readReg64 (r 21) = b.readReg64 (r 21) from rfl, same] <;> rfl,
      by rw [show t.mem = b.mem from rfl, same] <;> rfl, fun _ => rfl⟩

theorem reaches_receive {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ (s : State) (trace : List Trace) (arg : PollCall),
      Replay api owner socket owner none trace
        [.clock first, .poll arg (.signaled flags nonzero) pollRegisters] s none ∧
      arg.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 53 ∧
      Frame owner s ∧ SavedRegisters owner s ∧ s.status = .Running ∧ s.sp = localBase owner ∧
      s.pc = pcAt owner.pc ⟨28, by decide⟩ ∧ s.readReg64 (r 19) = (context owner).base ∧
      s.readReg64 (r 21) = (event owner).base := by
  let c : PollCompletion := .signaled flags nonzero
  obtain ⟨t, _, initial, initLen, stable, saved, live, sp, pc, src, _, output, timeout, _⟩ :=
    reaches_poll_setup entry first
  obtain ⟨a, _, arg, poll, reads, len, aLive, aPC, aSP, aStatus, aFrame, aSaved, aContext, _, aOutput, _⟩ :=
    poll_native_return entry stable live sp src pc (firstInterval deadline first) timeout
      (WindowsWait.interval_fits _ _) pollRegisters c saved
  obtain ⟨s, ts, choose, sPC, chooseLen, sLive, regs, sSP, memory⟩ :=
    poll_dispatch entry aFrame aLive aPC c aStatus
  change ts.length = 4 at chooseLen
  have saved : SavedRegisters owner s := by simpa only [SavedRegisters, memory] using aSaved
  exact ⟨s, _, arg, (initial.append poll).append choose, reads,
    by simp only [List.length_append, len, chooseLen]; omega, frame_same_memory memory.symm aFrame, saved,
    sLive, sSP.trans aSP, sPC, (after_diagnostic 19 (by decide) regs).trans (aContext.trans src),
    (after_diagnostic 21 (by decide) regs).trans (aOutput.trans output)⟩

theorem execute_receive_failure {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first pollRegisters receiveRegisters errorRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket) {e : UInt32}
    (failure : c.lastError = some e) :
    ∃ out trace pollArgs recvArgs,
      Replay api owner socket owner none trace
        [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters, .receive recvArgs c receiveRegisters,
          .lastError e errorRegisters] out none ∧
      pollArgs.arguments socket (firstInterval deadline first) ∧ recvArgs.arguments socket ∧
      trace.length ≤ 86 ∧ Returned owner out ∧ out.mem.read64 (event owner).base = 24 ∧
      out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) = e.toBitVec.zeroExtend 64 := by
  have failStatus : c.status = -1 := by
    cases caseC : c.reply <;> simp_all [ReceiveCompletion.lastError, ReceiveCompletion.status]
  have senderValid (t : State) : receiveSenderValid t c := by
    unfold receiveSenderValid
    cases mode : c.reply <;> simp_all [ReceiveCompletion.lastError]
  obtain ⟨s, _, pollArgs, initial, reads, initLen, frame, saved, live, sp, pc, src, output⟩ :=
    reaches_receive entry first pollRegisters flags nonzero
  let call := receiveAPIState api socket owner s
  let next := nativeReturn receiveRegisters c.status (receiveMemory c call) call
  obtain ⟨_, recv, len, nextLive, nextPC, nextSP, status, nextFrame, nextSaved, nextOutput⟩ :=
    receive_native_return entry frame live sp saved src pc output receiveRegisters c (senderValid call)
  obtain ⟨t, _, choose, tPC, chooseLen, tLive, tSP, tOutput, tMem, _⟩ :=
    dispatch_receive (s := next) entry nextFrame nextLive nextPC c status
  have tFrame := frame_same_memory tMem.symm nextFrame
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem] using nextSaved
  rw [if_pos failStatus] at tPC chooseLen
  obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
    publish_native_error entry tFrame tLive (tSP.trans nextSP) tPC (tOutput.trans nextOutput)
      tSaved e (c.lastError_valid failure) errorRegisters
  have chosen := (recv.append choose)
  rw [failure] at chosen
  obtain ⟨_, _, _, _, _, _, _, _, args, _⟩ := receive_enter entry frame live sp src pc output
  exact ⟨out, _, pollArgs, receiveCall call, (initial.append chosen).append close, reads,
    args, by simp only [List.length_append, len, chooseLen, closeLen]; omega, returned, size, tag, diagnostic⟩

end Discv5.ShellReceive.ARM64.Windows
