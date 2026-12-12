import Proofs.Discv5ShellReceiveARM64WindowsWinsock
import Proofs.Discv5ShellReceiveARM64WindowsPrologue
import Proofs.Discv5ShellReceiveARM64WindowsInterval
import Proofs.Discv5ShellReceiveARM64WindowsError
import Proofs.Discv5ShellReceiveARM64WindowsClock

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.Bucket.ARM64 (offset_in read64_write64)
open Discv5.ShellNow.ARM64.System (Completion)
open Discv5.ENREndpoint.ARM64 (read64_same write32_bytes word32Bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → Reg := .gpr

theorem local_offset (owner : State) (off : Nat) :
    localBase owner + BitVec.ofNat 64 off = (stack owner).base + BitVec.ofNat 64 (80+off) := by
  rw [BitVec.ofNat_add]
  simp only [localBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [← BitVec.add_assoc (-304 : Address)]
  rfl

theorem local_writes {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (off width : Nat) (fits : off + width ≤ 224) :
    Writes owner s (localBase owner + BitVec.ofNat 64 off) width := by
  rw [local_offset]
  exact stack_loan entry stable _ _ (by omega)

theorem local_reads {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (off width : Nat) (fits : off + width ≤ 224) :
    Reads owner s (localBase owner + BitVec.ofNat 64 off) width := by
  rw [local_offset]
  exact stack_reads entry stable _ _ (by change 80 + off + width ≤ 304; omega)

theorem local_aligned {api table socket deadline owner} {s : State}
    (entry : Entry api table socket deadline owner) (sp : s.sp = localBase owner) :
    s.spAligned = true := by
  apply Discv5.Bucket.ARM64.sp_aligned
  rw [sp, localBase, BitVec.toNat_sub_of_le (by change 224 ≤ owner.sp.toNat; have := entry.stackRoom; omega)]
  have room := entry.stackRoom
  have align := entry.stackAlignment
  change (owner.sp.toNat - 224) % 16 = 0
  omega

private theorem write32_frame {owner s : State} (stable : Frame owner s)
    (addr : Address) (value : BitVec 32) (owned : InLoan (ownerWrites owner) addr 4) :
    Frame owner (s.setMem (s.mem.write32 addr value)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a outside
    change (s.mem.write32 addr value).cells a = _
    rw [write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
    · exact stable.1 a outside
    · rintro ⟨i, fit, rfl⟩
      obtain ⟨region, member, covers⟩ := owned i (by simpa [word32Bytes] using fit)
      exact outside _ member covers
  · intro a
    change (s.mem.write32 addr value).perm a = _
    rw [write32_bytes, Discv5.Copy.ARM64.writeBytes_perm]
    exact stable.2.1 a
  · intro a n permit
    rw [show (s.setMem (s.mem.write32 addr value)).mem = s.mem.write32 addr value from rfl, write32_bytes]
    exact Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _
      (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _
        (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _
          (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ (stable.2.2 a n permit))))

theorem read_descriptor {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (src : s.readReg64 (r 19) = (context owner).base) (dst : BitVec 5)
    (decodeSlot : decode words[slot.val] = some (.ldr .W64 .X64 false (r dst) (.Offset (r 19) 0))) :
    let t := (s.writeReg64 (r dst) socket.descriptor.toBitVec).advancePC
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 1 := by
  let instr := Instr.ldr .W64 .X64 false (r dst) (.Offset (r 19) 0)
  let region := context owner
  have valid := entry.regionsValid region (by simp [region, stableData])
  have address : s.readReg64 (r 19) + 0#64 = region.base := by rw [BitVec.add_zero]; exact src
  have grant : Reads owner s region.base 8 := by
    refine ⟨fun j jf => ⟨region, by simp [region, ownerReads], offset_in valid (by change j < 64; omega)⟩, ?_⟩
    have all := entry.reads region (by simp [region, stableData])
    change owner.mem.canRead region.base 64 = true at all
    have split := Discv5.Copy.ARM64.canRead_split (m := owner.mem) (a := region.base) (p := 8) (n := 56)
    change owner.mem.canRead region.base 64 = _ at split
    rw [split] at all
    exact stable.2.2 _ _ (Bool.and_eq_true_iff.mp all).1
  have value : s.mem.read64 region.base = socket.descriptor.toBitVec := by
    rw [← entry.descriptor]
    apply read64_same
    intro j jf
    exact stable.1 _ (fun out allowed =>
      entry.immutable region (by simp [region, stableData]) out allowed _
        (offset_in valid (by change j < 64; omega)))
  have loan : AccessLoan owner s instr := by
    constructor
    · intro p n seen
      change some (s.readReg64 (r 19) + 0#64, 8) = some (p, n) at seen
      rw [address, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
    · intro p n seen
      contradiction
  have eval : (program owner.pc).evalInst instr s =
      (s.writeReg64 (r dst) socket.descriptor.toBitVec).advancePC := by
    have read : s.mem.canRead (s.readReg64 (r 19) + 0#64) 8 = true := by rw [address]; exact grant.2
    change (Discv5.Action.ARM64.program owner.pc).evalInst
      (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 19) 0#64)) s = _
    rw [Discv5.Action.ARM64.load_gpr _ _ _ _ _ read, address, value]
  exact arithmetic_step entry stable live slot pc decodeSlot loan eval

private def localStore (width : MemWidth) (src : BitVec 5) (off : Nat) : Instr :=
  .str width (r src) (.Offset .sp (BitVec.ofNat 64 off))

theorem store_local64 {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (sp : s.sp = localBase owner) (src : BitVec 5) (off : Nat) (fits : off + 8 ≤ 224)
    (dec : decode words[slot.val] = some (localStore .X64 src off)) :
    let out := (s.setMem (s.mem.write64 (s.sp + BitVec.ofNat 64 off) (s.readReg64 (r src)))).advancePC
    ∃ trace, Replay api owner socket s none trace [] out none ∧ trace.length = 1 ∧ Frame owner out := by
  have grant := local_writes entry stable off 8 fits
  rw [← sp] at grant
  have loan : AccessLoan owner s (localStore .X64 src off) := by
    constructor
    · simp [localStore, observe]
    · intro addr width seen
      change some (s.sp + BitVec.ofNat 64 off, 8) = some (addr, width) at seen
      rw [Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
  have aligned := local_aligned entry sp
  have computed : (program owner.pc).evalInst (localStore .X64 src off) s =
      (s.setMem (s.mem.write64 (s.sp + BitVec.ofNat 64 off) (s.readReg64 (r src)))).advancePC := by
    change (if !s.spAligned then _ else if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8) then _ else _) = _
    rw [aligned, grant.2]
    rfl
  obtain ⟨trace, run, len⟩ := arithmetic_step entry stable live slot pc dec loan computed
  exact ⟨trace, run, len, frame_same_memory rfl (frame_write64 stable _ _ grant.1)⟩

theorem store_local32 {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    (sp : s.sp = localBase owner) (src : BitVec 5) (off : Nat) (fits : off + 4 ≤ 224)
    (dec : decode words[slot.val] = some (localStore .W32 src off)) :
    let out := (s.setMem (s.mem.write32 (s.sp + BitVec.ofNat 64 off) (s.readReg32 (r src)))).advancePC
    ∃ trace, Replay api owner socket s none trace [] out none ∧ trace.length = 1 ∧ Frame owner out := by
  have grant := local_writes entry stable off 4 fits
  rw [← sp] at grant
  have loan : AccessLoan owner s (localStore .W32 src off) := by
    constructor
    · simp [localStore, observe]
    · intro addr width seen
      change some (s.sp + BitVec.ofNat 64 off, 4) = some (addr, width) at seen
      rw [Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
  have aligned := local_aligned entry sp
  have computed : (program owner.pc).evalInst (localStore .W32 src off) s =
      (s.setMem (s.mem.write32 (s.sp + BitVec.ofNat 64 off) (s.readReg32 (r src)))).advancePC := by
    change (if !s.spAligned then _ else if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 4) then _ else _) = _
    rw [aligned, grant.2]
    rfl
  obtain ⟨trace, run, len⟩ := arithmetic_step entry stable live slot pc dec loan computed
  exact ⟨trace, run, len, frame_same_memory rfl (write32_frame stable _ _ grant.1)⟩

private def pollDescriptor (socket : Socket) (s : State) : State :=
  (s.writeReg64 (r 9) socket.descriptor.toBitVec).advancePC

private def pollStoreDescriptor (socket : Socket) (s : State) : State :=
  let t := pollDescriptor socket s
  (t.setMem (t.mem.write64 (t.sp + 136) (t.readReg64 (r 9)))).advancePC

private def pollEvents (socket : Socket) (s : State) : State :=
  ((pollStoreDescriptor socket s).writeReg32 (r 9) 256).advancePC

private def pollStoreEvents (socket : Socket) (s : State) : State :=
  let t := pollEvents socket s
  (t.setMem (t.mem.write32 (t.sp + 144) (t.readReg32 (r 9)))).advancePC

private def pollPointer (socket : Socket) (s : State) : State :=
  let t := pollStoreEvents socket s
  (t.writeReg64 .x0 (t.sp + 136)).advancePC

def pollSetup (socket : Socket) (s : State) : State :=
  ((pollPointer socket s).writeReg32 .x1 1).advancePC

theorem poll_setup {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨17, by decide⟩) :
    let t := pollSetup socket s
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 6 ∧
      Frame owner t ∧ t.status = .Running ∧ t.sp = localBase owner ∧ t.pc = pcAt owner.pc ⟨23, by decide⟩ ∧
      t.readReg64 .x0 = localBase owner + 136 ∧ t.readReg64 .x1 = 1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.mem = (s.mem.write64 (localBase owner + 136) socket.descriptor.toBitVec).write32 (localBase owner + 144) 256 := by
  let a := pollDescriptor socket s
  let b := pollStoreDescriptor socket s
  let c := pollEvents socket s
  let d := pollStoreEvents socket s
  let e := pollPointer socket s
  let t := pollSetup socket s
  have next (i : Nat) (fit : i + 1 < words.length) :
      pcAt owner.pc ⟨i, by omega⟩ + 4#64 = pcAt owner.pc ⟨i+1, fit⟩ := by
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have aPC : a.pc = pcAt owner.pc ⟨18, by decide⟩ := by
    change s.pc + 4#64 = _
    exact pc ▸ next 17 (by decide)
  have bPC : b.pc = pcAt owner.pc ⟨19, by decide⟩ := by
    change a.pc + 4#64 = _
    exact aPC ▸ next 18 (by decide)
  have cPC : c.pc = pcAt owner.pc ⟨20, by decide⟩ := by
    change b.pc + 4#64 = _
    exact bPC ▸ next 19 (by decide)
  have dPC : d.pc = pcAt owner.pc ⟨21, by decide⟩ := by
    change c.pc + 4#64 = _
    exact cPC ▸ next 20 (by decide)
  have ePC : e.pc = pcAt owner.pc ⟨22, by decide⟩ := by
    change d.pc + 4#64 = _
    exact dPC ▸ next 21 (by decide)
  have tPC : t.pc = pcAt owner.pc ⟨23, by decide⟩ := by
    change e.pc + 4#64 = _
    exact ePC ▸ next 22 (by decide)
  obtain ⟨ta, aa, la⟩ := read_descriptor entry stable live ⟨17, by decide⟩ pc src 9 (by decide +kernel)
  obtain ⟨tb, ab, lb, frameB⟩ :=
    store_local64 entry (s := a) stable live ⟨18, by decide⟩ aPC sp 9 136 (by decide) (by decide +kernel)
  have loadEvents : (program owner.pc).evalInst (.moveWide .W32 .MOVZ (r 9) 256 0) b = c := rfl
  obtain ⟨tc, ac, lc⟩ := arithmetic_step (s := b) entry frameB live ⟨19, by decide⟩ bPC
    (by decide +kernel) (by constructor <;> simp [observe]) loadEvents
  obtain ⟨td, ad, ld, frameD⟩ :=
    store_local32 entry (s := c) frameB live ⟨20, by decide⟩ cPC sp 9 144 (by decide) (by decide +kernel)
  have address : (program owner.pc).evalInst (.addSubImm .W64 .ADD .x0 .sp 136 false) d = e := by
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, pollPointer, e, d,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, AddWithCarry64]
    congr 1
    generalize (pollStoreEvents socket s).sp = x
    bv_decide
  obtain ⟨te, ae, le⟩ := arithmetic_step (s := d) entry frameD live ⟨21, by decide⟩ dPC
    (by decide +kernel) (by constructor <;> simp [observe]) address
  have count : (program owner.pc).evalInst (.moveWide .W32 .MOVZ .x1 1 0) e = t := rfl
  obtain ⟨tt, atTop, lt⟩ := arithmetic_step (s := e) entry frameD live ⟨22, by decide⟩ ePC
    (by decide +kernel) (by constructor <;> simp [observe]) count
  have replay := ((((aa.append ab).append ac).append ad).append ae).append atTop
  refine ⟨_, replay, by simp [la, lb, lc, ld, le, lt], frameD, live, sp, tPC, ?_, rfl, rfl, ?_⟩
  · change s.sp + 136 = _
    rw [sp]
  · change (s.mem.write64 (s.sp + 136) socket.descriptor.toBitVec).write32 (s.sp + 144) 256 = _
    rw [sp]

private theorem read_poll_events (m : Memory) (p : Address) :
    (m.write32 p 256).read16 p = 256 := by
  simp [Memory.read16, Memory.read8, Memory.write32, Memory.write16, Memory.write8, BitVec.add_assoc]

private theorem descriptor_before_events (m : Memory) (p : Address) (fd : Address) :
    ((m.write64 p fd).write32 (p + 8) 256).read64 p = fd := by
  calc
    _ = (m.write64 p fd).read64 p := by
      apply read64_same
      intro j hj
      rw [write32_bytes, Discv5.Copy.ARM64.writeBytes_outside]
      rintro ⟨k, fit, same⟩
      have kf : k < 4 := by simpa [word32Bytes] using fit
      change p + BitVec.ofNat 64 j = p + BitVec.ofNat 64 8 + BitVec.ofNat 64 k at same
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
      have n := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
      simp only [BitVec.toNat_ofNat] at n
      rw [Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 8+k < 2^64)] at n
      omega
    _ = fd := read64_write64 m p fd

private theorem saved_after_local (owner : State) {localOff i savedOff j : Nat}
    (lower : localOff + i < 160) (upper : savedOff + j < 64) :
    savedBase owner + BitVec.ofNat 64 savedOff + BitVec.ofNat 64 j ≠
      localBase owner + BitVec.ofNat 64 localOff + BitVec.ofNat 64 i := by
  have base : savedBase owner = localBase owner + BitVec.ofNat 64 160 := by
    simp only [savedBase, localBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base]
  intro eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj (localBase owner)).mp eq)
  simp only [BitVec.toNat_ofNat] at n
  rw [Nat.mod_eq_of_lt (by omega : 160 + savedOff + j < 2^64),
    Nat.mod_eq_of_lt (by omega : localOff + i < 2^64)] at n
  omega

private theorem poll_preserves_saved {owner s call out : State}
    (before : SavedRegisters owner s)
    (ready : call.mem =
      (s.mem.write64 (localBase owner + 136) (pollCall call).descriptor).write32 (localBase owner + 144) 256)
    (ptr : (pollCall call).record = localBase owner + 136)
    (completion : PollCompletion) (ret : out.mem = pollMemory completion call) :
    SavedRegisters owner out := by
  have retained (off : Nat) (fit : off + 8 ≤ 64) :
      out.mem.read64 (savedBase owner + BitVec.ofNat 64 off) =
        s.mem.read64 (savedBase owner + BitVec.ofNat 64 off) := by
    apply read64_same
    intro j jf
    let a := savedBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j
    have old : call.mem.cells a = s.mem.cells a := by
      rw [ready, write32_bytes, Discv5.Copy.ARM64.writeBytes_outside,
        Discv5.Bucket.ARM64.write64_outside]
      · rintro ⟨i, bound, hit⟩
        exact saved_after_local owner (localOff := 136) (by omega) (by omega) hit
      · rintro ⟨i, bound, hit⟩
        have := (show (word32Bytes 256).length = 4 from rfl) ▸ bound
        exact saved_after_local owner (localOff := 144) (by omega) (by omega) hit
    change out.mem.cells a = s.mem.cells a
    rw [ret]
    cases flags : completion.revents with
    | none => simpa [pollMemory, flags] using old
    | some bits =>
      simp only [pollMemory, flags, Option.elim_some, ptr, BitVec.add_assoc]
      have asBytes : call.mem.write16 (localBase owner + 146) bits =
          call.mem.writeBytes (localBase owner + 146) [bits.extractLsb' 0 8, bits.extractLsb' 8 8] := by
        simp [Memory.write16, Memory.writeBytes, BitVec.add_zero]
      change (call.mem.write16 (localBase owner + 146) bits).cells a = _
      rw [asBytes, Discv5.Copy.ARM64.writeBytes_outside]
      · exact old
      · rintro ⟨i, bound, hit⟩
        have := (show ([bits.extractLsb' 0 8, bits.extractLsb' 8 8]).length = 2 from rfl) ▸ bound
        exact saved_after_local owner (localOff := 146) (by omega) (by omega) hit
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56⟩ := before
  have first : out.mem.read64 (savedBase owner) = s.mem.read64 (savedBase owner) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using retained 0 (by decide)
  exact ⟨first.trans h0, (retained 8 (by decide)).trans h8, (retained 16 (by decide)).trans h16,
    (retained 24 (by decide)).trans h24, (retained 32 (by decide)).trans h32, (retained 40 (by decide)).trans h40,
    (retained 48 (by decide)).trans h48, (retained 56 (by decide)).trans h56⟩

theorem poll_native_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨17, by decide⟩)
    (ms : Nat) (timeout : ((s.readReg64 .x2).truncate 32).toNat = ms) (bounded : ms ≤ maxPollInterval)
    (registers : Completion) (completion : PollCompletion) (saved : SavedRegisters owner s) :
    ∃ (out : State) (trace : List Trace) (args : PollCall),
      Replay api owner socket s none trace [.poll args completion registers] out completion.lastError ∧
      args.arguments socket ms ∧ trace.length = 11 ∧ out.status = .Running ∧
      out.pc = pcAt owner.pc ⟨24, by decide⟩ ∧ out.sp = localBase owner ∧
      (out.readReg64 .x0).truncate 32 = completion.status ∧ Frame owner out ∧
      SavedRegisters owner out ∧ out.readReg64 (r 19) = s.readReg64 (r 19) ∧
      out.readReg64 (r 20) = s.readReg64 (r 20) ∧ out.readReg64 (r 21) = s.readReg64 (r 21) ∧
      out.readReg64 (r 22) = s.readReg64 (r 22) := by
  let setup := pollSetup socket s
  let child := Winsock.poll.enterThunk owner setup
  let call := Winsock.poll.apiState owner child api
  obtain ⟨t1, run1, len1, frame1, live1, sp1, pc1, ptr, one, x2, memory⟩ :=
    poll_setup entry stable live sp src pc
  obtain ⟨t2, run2, len2, live2, apiPC, link, childSP, frame2⟩ :=
    winsock_call (pending := none) (s := setup) entry frame1 .poll live1 pc1
  have ptrCall : (pollCall call).record = localBase owner + 136 := ptr
  have count : (pollCall call).count = 1 := by
    change (setup.readReg64 .x1).truncate 32 = _
    rw [one]
    rfl
  have waitArg : (pollCall call).timeout.toNat = ms := by
    change ((setup.readReg64 .x2).truncate 32).toNat = _
    rw [x2, timeout]
  have memCall : call.mem =
      (s.mem.write64 (localBase owner + 136) socket.descriptor.toBitVec).write32 (localBase owner + 144) 256 := memory
  have desc : (pollCall call).descriptor = socket.descriptor.toBitVec := by
    change call.mem.read64 (pollCall call).record = _
    rw [ptrCall, memCall]
    have read := descriptor_before_events s.mem (localBase owner + 136) socket.descriptor.toBitVec
    rw [BitVec.add_assoc] at read
    exact read
  have events : (pollCall call).events = 0x0100 := by
    change call.mem.read16 ((pollCall call).record + 8) = _
    rw [ptrCall, memCall, BitVec.add_assoc]
    exact read_poll_events (s.mem.write64 (localBase owner + 136) socket.descriptor.toBitVec) (localBase owner + 144)
  have args : (pollCall call).arguments socket ms := ⟨count, waitArg, bounded, desc, events⟩
  have grant : pollLoan owner call := by
    constructor
    · rw [ptrCall]
      exact local_reads entry frame2 136 10 (by decide)
    · rw [ptrCall, BitVec.add_assoc]
      exact local_writes entry frame2 146 2 (by decide)
  have callSP : call.sp = localBase owner := childSP.trans sp1
  let out := nativeReturn registers completion.status (pollMemory completion call) call
  have step : Replay api owner socket call none
      [.poll call.pc (pollCall call)] [.poll (pollCall call) completion registers] out completion.lastError :=
    .poll registers completion live2 apiPC link callSP args grant (.done _ _)
  have status : (out.readReg64 .x0).truncate 32 = completion.status := by
    change ((registers.scratch 0).extractLsb' 32 32 ++ completion.status).truncate 32 = _
    generalize (registers.scratch 0).extractLsb' 32 32 = high
    generalize completion.status = low
    bv_decide
  have retFrame : Frame owner out := by
    cases revents : completion.revents with
    | none =>
        apply frame_same_memory (s := call) _ frame2
        simp [out, nativeReturn, pollMemory, revents, State.setMem]
    | some bits =>
        let p := (pollCall call).record + 10
        let low := (call.setMem (call.mem.write8 p (bits.extractLsb' 0 8)))
        have lo : InLoan (ownerWrites owner) p 1 := by
          intro j jf
          exact grant.2.1 j (by omega)
        have hi : InLoan (ownerWrites owner) (p + 1) 1 := by
          intro j jf
          have zero : j = 0 := by omega
          subst j
          simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant.2.1 1 (by decide)
        apply frame_same_memory (s := low.setMem (low.mem.write8 (p+1) (bits.extractLsb' 8 8)))
          _ (frame_write8 (frame_write8 frame2 _ _ lo) _ _ hi)
        simp [out, nativeReturn, pollMemory, revents, Memory.write16, State.setMem, low, p]
  have retSaved : SavedRegisters owner out := poll_preserves_saved saved (desc.symm ▸ memCall)
    ptrCall completion rfl
  exact ⟨out, _, pollCall call, (run1.append run2).append step, args, by simp [len1, len2],
    live2, link, callSP, status, retFrame, retSaved, rfl, rfl, rfl, rfl⟩

private def clearDiagnostic : Instr := .moveWide .W64 .MOVZ (r 23) 0 0
private def compareFailure : Instr := .addSubImm .W32 .ADDS .xzr .x0 1 false
private def jumpFailure : Instr := .bCond .EQ 156
private def jumpTimeout : Instr := .cbz .W32 false .x0 124

private theorem poll_branch_step {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (slot : Slot) (live : s.status = .Running) (pc : s.pc = pcAt owner.pc slot)
    (i : Instr) (decoded : decode words[slot.val] = some i) (pending : Option UInt32)
    (read : (observe i s).read = none) (write : (observe i s).write = none)
    (computed : (program owner.pc).evalInst i s = t) :
    Replay api owner socket s pending [.nativeInstruction (observe i s)] [] t pending := by
  have step := retire_wrapper (error := pending) entry (loaded_wrapper entry stable)
    slot live pc decoded (by
      constructor <;> intro a n seen
      · rw [read] at seen; contradiction
      · rw [write] at seen; contradiction)
  rwa [computed] at step

private theorem compare_failure_effect (base : Address) (s : State) :
    (program base).evalInst compareFailure s =
      (s.setPState (AddWithCarry32 (s.readReg32 .x0) 1 false).2).advancePC := by
  simp [compareFailure, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.readReg32, State.writeReg, State.writeReg32, State.writeReg64]

private theorem compare_failure_taken (v : BitVec 32) :
    ConditionHolds .EQ (AddWithCarry32 v 1 false).2 = (v == -1) := by
  unfold ConditionHolds AddWithCarry32
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_decide

private theorem cbz32_effect (base : Address) (s : State) (reg : Reg) (offset : Address) :
    (program base).evalInst (.cbz .W32 false reg offset) s =
      if (s.readReg64 reg).truncate 32 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  change (if (((s.readReg64 reg).truncate 32).zeroExtend 64 == 0#64) then
    s.setPC (s.pc + offset) else s.advancePC) = _
  generalize (s.readReg64 reg).truncate 32 = value
  by_cases zero : value = 0
  · simp only [zero, if_pos (rfl : (0#32) = 0)]
    rfl
  · have wide : (value.zeroExtend 64) ≠ 0#64 := by
      intro eq
      apply zero
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
        congrArg BitVec.toNat eq
    rw [beq_eq_false_iff_ne.mpr wide, if_neg zero]
    rfl

def pollContinuation : PollCompletion → Slot
  | .failed .. => ⟨65, by decide⟩
  | .timedOut => ⟨58, by decide⟩
  | .signaled .. => ⟨28, by decide⟩

theorem poll_dispatch {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨24, by decide⟩)
    (c : PollCompletion) (status : (s.readReg64 .x0).truncate 32 = c.status) :
    ∃ (out : State) (trace : List Trace),
      Replay api owner socket s c.lastError trace [] out c.lastError ∧
      out.pc = pcAt owner.pc (pollContinuation c) ∧ trace.length = (if c.status = -1 then 3 else 4) ∧
      out.status = .Running ∧ out.regs = (s.writeReg64 (r 23) 0).regs ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  let a := (s.writeReg64 (r 23) 0).advancePC
  let b := (a.setPState (AddWithCarry32 (a.readReg32 .x0) 1 false).2).advancePC
  let d := if c.status = -1 then b.setPC (b.pc + 156) else b.advancePC
  let e := if c.status = 0 then d.setPC (d.pc + 124) else d.advancePC
  have aPC : a.pc = pcAt owner.pc ⟨25, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have bPC : b.pc = pcAt owner.pc ⟨26, by decide⟩ := by
    change a.pc + 4#64 = _
    rw [aPC]
    simp [pcAt, BitVec.add_assoc]
  have wide : a.readReg32 .x0 = c.status := status
  have fail : ConditionHolds .EQ b.pstate = (c.status == -1) := by
    change ConditionHolds .EQ (AddWithCarry32 (a.readReg32 .x0) 1 false).2 = _
    rw [compare_failure_taken, wide]
  have jump : (program owner.pc).evalInst jumpFailure b = d := by
    change (if ConditionHolds .EQ b.pstate then b.setPC (b.pc + 156) else b.advancePC) = _
    rw [fail]
    simp [d]
  have da := poll_branch_step entry stable ⟨24, by decide⟩ live pc clearDiagnostic
    (by decide +kernel) c.lastError rfl rfl (show (program owner.pc).evalInst clearDiagnostic s = a from rfl)
  have db := poll_branch_step (s := a) entry stable ⟨25, by decide⟩ live aPC compareFailure
    (by decide +kernel) c.lastError rfl rfl (compare_failure_effect _ _)
  have dd := poll_branch_step (s := b) entry stable ⟨26, by decide⟩ live bPC jumpFailure
    (by decide +kernel) c.lastError rfl rfl jump
  by_cases failed : c.status = -1
  · have selected : pollContinuation c = ⟨65, by decide⟩ := by
      cases c with
      | failed => rfl
      | timedOut => exact False.elim ((by decide : (0#32) ≠ -1) failed)
      | signaled => exact False.elim ((by decide : (1#32) ≠ -1) failed)
    have target : d.pc = pcAt owner.pc (pollContinuation c) := by
      simp only [d, if_pos failed, State.setPC, bPC, selected, pcAt, BitVec.add_assoc]
      rfl
    exact ⟨d, _, (da.append db).append dd, target,
      by simp only [List.length_append, List.length_cons, List.length_nil, if_pos failed],
      by simpa [d, failed, State.setPC] using live,
      by rw [show d = b.setPC (b.pc + 156) from if_pos failed]; rfl,
      by simp [d, failed, State.setPC, b, State.setPState, State.advancePC, a, State.writeReg64, State.writeReg],
      by simp [d, failed, State.setPC, b, State.setPState, State.advancePC, a, State.writeReg64, State.writeReg]⟩
  · have dPC : d.pc = pcAt owner.pc ⟨27, by decide⟩ := by
      simp only [d, if_neg failed, State.advancePC, bPC, pcAt, BitVec.add_assoc]
      rfl
    have dState : d = b.advancePC := if_neg failed
    have dLive : d.status = .Running := by rw [dState]; exact live
    have dFrame : Frame owner d := by rw [dState]; exact stable
    have dStatus : d.readReg32 .x0 = c.status := by rw [dState]; exact wide
    have branch : (program owner.pc).evalInst jumpTimeout d = e := by
      change (program owner.pc).evalInst (.cbz .W32 false .x0 124) d = _
      change (d.readReg64 .x0).truncate 32 = c.status at dStatus
      rw [cbz32_effect, dStatus]
    have de := poll_branch_step entry dFrame ⟨27, by decide⟩ dLive dPC jumpTimeout
      (by decide +kernel) c.lastError rfl rfl branch
    have target : e.pc = pcAt owner.pc (pollContinuation c) := by
      unfold e
      cases c with
      | failed => exact False.elim (failed rfl)
      | timedOut =>
        simp only [PollCompletion.status, if_pos (rfl : 0#32 = 0), State.setPC, dPC, pollContinuation, pcAt, BitVec.add_assoc]
        rfl
      | signaled =>
        simp only [PollCompletion.status, if_neg (by decide : 1#32 ≠ 0), State.advancePC, dPC, pollContinuation, pcAt, BitVec.add_assoc]
        rfl
    have eLive : e.status = .Running := by
      unfold e
      split <;> exact dLive
    have eRegs : e.regs = (s.writeReg64 (r 23) 0).regs := by
      unfold e
      rw [dState]
      split <;> rfl
    have eSP : e.sp = s.sp := by
      unfold e
      rw [dState]
      split <;> rfl
    have eMem : e.mem = s.mem := by
      unfold e
      rw [dState]
      split <;> rfl
    exact ⟨e, _, ((da.append db).append dd).append de, target,
      by simp only [List.length_append, List.length_cons, List.length_nil, if_neg failed], eLive, eRegs, eSP, eMem⟩

theorem poll_timeout_dispatch {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨58, by decide⟩) :
    ∃ (out : State) (trace : List Trace),
      Replay api owner socket s none trace [] out none ∧ trace.length = 1 ∧
      out.pc = pcAt owner.pc (if (s.readReg64 (r 22)).truncate 32 = 0 then ⟨67, by decide⟩ else ⟨59, by decide⟩) ∧
      out.status = .Running ∧ out.regs = s.regs ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  let instr := Instr.cbz .W32 false (r 22) 36
  let out := if (s.readReg64 (r 22)).truncate 32 = 0 then s.setPC (s.pc + 36) else s.advancePC
  have computed : (program owner.pc).evalInst instr s = out := cbz32_effect _ _ _ _
  have replay := poll_branch_step entry stable ⟨58, by decide⟩ live pc instr
    (by decide +kernel) none rfl rfl computed
  by_cases zero : (s.readReg64 (r 22)).truncate 32 = 0
  · have state : out = s.setPC (s.pc + 36) := if_pos zero
    have next : out.pc = pcAt owner.pc ⟨67, by decide⟩ := by
      rw [state]
      change s.pc + 36#64 = _
      rw [pc]
      simp [pcAt, BitVec.add_assoc]
    exact ⟨out, _, replay, rfl, by rwa [if_pos zero], state ▸ live, state ▸ rfl, state ▸ rfl, state ▸ rfl⟩
  · have state : out = s.advancePC := if_neg zero
    have next : out.pc = pcAt owner.pc ⟨59, by decide⟩ := by
      rw [state]
      change s.pc + 4#64 = _
      rw [pc]
      simp [pcAt, BitVec.add_assoc]
    exact ⟨out, _, replay, rfl, by rwa [if_neg zero], state ▸ live, state ▸ rfl, state ▸ rfl, state ▸ rfl⟩

private theorem after_diagnostic {a b : State} (reg : BitVec 5) (apart : reg ≠ 23)
    (regs : b.regs = (a.writeReg64 (r 23) 0).regs) :
    b.readReg64 (r reg) = a.readReg64 (r reg) := by
  have different : reg ≠ 23#5 := apart
  simp [State.readReg64, regs, State.writeReg64, RegFile.read, RegFile.write, different]

theorem poll_failure_and_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner) (saved : SavedRegisters owner s)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨17, by decide⟩)
    (output : s.readReg64 (r 21) = (event owner).base) (ms : Nat)
    (timeout : ((s.readReg64 .x2).truncate 32).toNat = ms) (bounded : ms ≤ maxPollInterval)
    (e : UInt32) (valid : validError .windows e) (flags : Option (BitVec 16))
    (pollRegisters errorRegisters : Completion) :
    ∃ out trace args,
      Replay api owner socket s none trace [.poll args (.failed e valid flags) pollRegisters,
        .lastError e errorRegisters] out none ∧
      args.arguments socket ms ∧ trace.length = 32 ∧ Returned owner out ∧
      out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) = e.toBitVec.zeroExtend 64 := by
  let c : PollCompletion := .failed e valid flags
  obtain ⟨a, _, args, poll, arg, pollLen, aLive, aPC, aSP, aStatus, aFrame, aSaved, _, _, aOutput, _⟩ :=
    poll_native_return entry stable live sp src pc ms timeout bounded pollRegisters c saved
  obtain ⟨b, _, choose, bPC, chooseLen, bLive, bRegs, bSP, bMem⟩ := poll_dispatch entry aFrame aLive aPC c aStatus
  have bSaved : SavedRegisters owner b := by simpa only [SavedRegisters, bMem] using aSaved
  have bFrame := frame_same_memory bMem.symm aFrame
  have bOutput := (after_diagnostic 21 (by decide) bRegs).trans (aOutput.trans output)
  obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
    publish_native_error entry bFrame bLive (bSP.trans aSP) bPC bOutput bSaved e valid errorRegisters
  exact ⟨out, _, args, (poll.append choose).append close, arg,
    by simp only [List.length_append, pollLen, chooseLen, closeLen]; rfl, returned, size, tag, diagnostic⟩

theorem poll_timeout_and_return {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner) (saved : SavedRegisters owner s)
    (src : s.readReg64 (r 19) = (context owner).base) (pc : s.pc = pcAt owner.pc ⟨17, by decide⟩)
    (output : s.readReg64 (r 21) = (event owner).base)
    (deadlinePtr : s.readReg64 (r 20) = (deadlineWord owner).base) (ms : Nat)
    (timeout : ((s.readReg64 .x2).truncate 32).toNat = ms) (bounded : ms ≤ maxPollInterval)
    (savedInterval : ((s.readReg64 (r 22)).truncate 32).toNat = ms)
    (pollRegisters confirmation : Completion) :
    ∃ out trace args,
      Replay api owner socket s none trace
        (.poll args .timedOut pollRegisters :: if ms = 0 then [] else [.clock confirmation]) out none ∧
      args.arguments socket ms ∧ trace.length ≤ 55 ∧ Returned owner out ∧
      out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) =
        (if ms = 0 ∨ deadline.toNat ≤
            (Discv5.ShellNow.ARM64.System.result .windows confirmation.value).toNat then 0 else 1237) := by
  obtain ⟨a, _, args, poll, arg, pollLen, aLive, aPC, aSP, aStatus, aFrame, aSaved, _, aDeadline, aOutput, aInterval⟩ :=
    poll_native_return entry stable live sp src pc ms timeout bounded pollRegisters .timedOut saved
  obtain ⟨b, tb, choose, bPC, chooseLen, bLive, bRegs, bSP, bMem⟩ :=
    poll_dispatch entry aFrame aLive aPC .timedOut aStatus
  change tb.length = 4 at chooseLen
  have bFrame := frame_same_memory bMem.symm aFrame
  obtain ⟨t, _, check, checkLen, tPC, tLive, tRegs, tSP, tMem⟩ := poll_timeout_dispatch entry bFrame bLive bPC
  have tFrame := frame_same_memory tMem.symm bFrame
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem, bMem] using aSaved
  have reg (i : BitVec 5) : t.readReg64 (r i) = b.readReg64 (r i) := by
    simp [State.readReg64, tRegs]
  have tOutput := (reg 21).trans ((after_diagnostic 21 (by decide) bRegs).trans (aOutput.trans output))
  have tDeadline := (reg 20).trans ((after_diagnostic 20 (by decide) bRegs).trans (aDeadline.trans deadlinePtr))
  have tZero : t.readReg64 (r 23) = 0 := by
    rw [reg]
    change b.regs.regs 23 = _
    rw [bRegs]
    rfl
  have tStack := tSP.trans (bSP.trans aSP)
  have bInterval : ((b.readReg64 (r 22)).truncate 32).toNat = ms := by
    rw [after_diagnostic 22 (by decide) bRegs, aInterval, savedInterval]
  have zero : ((b.readReg64 (r 22)).truncate 32 = 0) ↔ ms = 0 := by
    constructor
    · intro eq
      rw [eq] at bInterval
      exact bInterval.symm
    · intro eq
      apply BitVec.eq_of_toNat_eq
      rw [bInterval, eq]
      rfl
  by_cases immediate : ms = 0
  · rw [if_pos (zero.mpr immediate)] at tPC
    obtain ⟨out, _, close, closeLen, returned, _, size, tag, diagnostic⟩ :=
      publish_idle_and_return entry tFrame tLive tOutput tPC tSaved tStack
    rw [tOutput] at size tag
    rw [tOutput, tZero] at diagnostic
    rw [if_pos immediate, if_pos (Or.inl immediate)]
    exact ⟨out, _, args, ((poll.append choose).append check).append close, arg,
      by simp only [List.length_append, pollLen, chooseLen, checkLen, closeLen, PollCompletion.status]; decide,
      returned, size, tag, diagnostic⟩
  · rw [if_neg (fun eq => immediate (zero.mp eq))] at tPC
    obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
      confirm_clock_and_return entry tFrame tLive tStack tPC tOutput tDeadline tZero tSaved confirmation
    rw [if_neg immediate]
    exact ⟨out, _, args, ((poll.append choose).append check).append close, arg,
      by simp only [List.length_append, pollLen, chooseLen, checkLen, PollCompletion.status, if_neg (by decide : (0#32) ≠ -1)]; omega,
      returned, size, tag, by simpa only [immediate, false_or] using diagnostic⟩

def firstInterval (deadline : UInt64) (first : Completion) : Nat :=
  WindowsWait.interval deadline
    (UInt64.ofBitVec (Discv5.ShellNow.ARM64.System.result .windows first.value))

theorem reaches_poll_setup {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first : Completion) :
    ∃ (s : State) (trace : List Trace),
      Replay api owner socket owner none trace [.clock first] s none ∧ trace.length ≤ 38 ∧
      Frame owner s ∧ SavedRegisters owner s ∧ s.status = .Running ∧ s.sp = localBase owner ∧
      s.pc = pcAt owner.pc ⟨17, by decide⟩ ∧
      s.readReg64 (r 19) = (context owner).base ∧ s.readReg64 (r 20) = (deadlineWord owner).base ∧
      s.readReg64 (r 21) = (event owner).base ∧
      ((s.readReg64 .x2).truncate 32).toNat = firstInterval deadline first ∧
      ((s.readReg64 (r 22)).truncate 32).toNat = firstInterval deadline first := by
  obtain ⟨a, _, clock, clockLen, frame, saved, ready, pc, sp, src, input, output, deadlineValue, firstValue⟩ :=
    first_clock_and_inputs entry first
  obtain ⟨_, interval, len, nextPC, live, mem, stk, contextPtr, deadlinePtr, eventPtr⟩ :=
    calculate_interval_replay entry frame ready pc
  let s := calculateInterval owner.pc a
  have stable := frame_same_memory mem.symm frame
  have intact : SavedRegisters owner s := by simpa only [SavedRegisters, mem] using saved
  obtain ⟨v, savedV⟩ := interval_registers owner.pc a
  have count : ((s.readReg64 .x2).truncate 32).toNat = firstInterval deadline first := by
    change (BitVec.truncate 32 ((calculateInterval owner.pc a).readReg64 .x2)).toNat = _
    rw [v, deadlineValue, firstValue]
    exact WindowsWait.pollArgument deadline _
  have savedV32 : ((s.readReg64 (r 22)).truncate 32).toNat = firstInterval deadline first := by
    change ((calculateInterval owner.pc a).readReg64 (r 22) |>.truncate 32).toNat = _
    rw [savedV, deadlineValue, firstValue]
    have low (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_decide
    rw [low]
    exact WindowsWait.pollArgument deadline _
  exact ⟨s, _, clock.append interval, by simp only [List.length_append, len]; omega,
    stable, intact, live, stk.trans sp, nextPC, contextPtr.trans src, deadlinePtr.trans input,
    eventPtr.trans output, count, savedV32⟩

theorem execute_poll_failure {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first : Completion)
    (e : UInt32) (valid : validError .windows e) (flags : Option (BitVec 16))
    (pollRegisters errorRegisters : Completion) :
    ∃ out trace args,
      Replay api owner socket owner none trace
        [.clock first, .poll args (.failed e valid flags) pollRegisters, .lastError e errorRegisters] out none ∧
      args.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 70 ∧ Returned owner out ∧
      out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) = e.toBitVec.zeroExtend 64 := by
  obtain ⟨s, _, initial, initLen, frame, saved, ready, sp, pc, src, _, output, interval, _⟩ :=
    reaches_poll_setup entry first
  obtain ⟨out, _, args, tail, reads, tailLen, returned, size, tag, errno⟩ :=
    poll_failure_and_return entry frame ready sp saved src pc output (firstInterval deadline first) interval
      (WindowsWait.interval_fits _ _) e valid flags pollRegisters errorRegisters
  exact ⟨out, _, args, initial.append tail, reads, by simp only [List.length_append, tailLen]; omega,
    returned, size, tag, errno⟩

theorem execute_poll_timeout {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first : Completion)
    (pollRegisters confirmation : Completion) :
    ∃ out trace args,
      Replay api owner socket owner none trace
        (.clock first :: .poll args .timedOut pollRegisters ::
          if firstInterval deadline first = 0 then [] else [.clock confirmation]) out none ∧
      args.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 93 ∧ Returned owner out ∧
      out.mem.read64 (event owner).base = 24 ∧ out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) =
        (if firstInterval deadline first = 0 ∨ deadline.toNat ≤
            (Discv5.ShellNow.ARM64.System.result .windows confirmation.value).toNat then 0 else 1237) := by
  obtain ⟨s, _, initial, initLen, frame, saved, ready, sp, pc, src, input, output, interval, intervalSaved⟩ :=
    reaches_poll_setup entry first
  obtain ⟨out, _, args, tail, reads, tailLen, returned, size, tag, diagnostic⟩ :=
    poll_timeout_and_return entry frame ready sp saved src pc output input (firstInterval deadline first) interval
      (WindowsWait.interval_fits _ _) intervalSaved pollRegisters confirmation
  exact ⟨out, _, args, initial.append tail, reads, by simp only [List.length_append]; omega, returned, size, tag, diagnostic⟩

end Discv5.ShellReceive.ARM64.Windows
