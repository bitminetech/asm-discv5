import Proofs.Discv5ShellReceiveARM64WindowsWinsock
import Proofs.Discv5ShellReceiveARM64WindowsPrologue
import Proofs.Discv5ShellReceiveARM64WindowsInterval

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same write32_bytes word32Bytes)

set_option maxRecDepth 4096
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

end Discv5.ShellReceive.ARM64.Windows
