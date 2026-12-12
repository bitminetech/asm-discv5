import ImportedProofs.Discv5PacketDecode.ARM64.FlagNonce
import ImportedProofs.Discv5PacketDecode.ARM64.CopyEntry
import Proofs.Discv5CopyARM64Memory

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Copy.ARM64 (Completed destination source size kept readBytes Within)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

structure CopyResult (target : Addr) (start finish : State) (src dst : Region) : Prop where
  returned : finish.pc = start.pc + 4#64
  live : finish.status = .Running
  preserved : kept finish = kept (called start target)
  destination : finish.readReg64 .x0 = dst.base + BitVec.ofNat 64 dst.bytes
  data : readBytes finish.mem dst.base dst.bytes = readBytes start.mem src.base src.bytes
  frame : ∀ p, ¬ dst.Contains p → finish.mem.cells p = start.mem.cells p

private theorem copy_reference_identity (bytes : List (BitVec 8)) : Discv5.Copy.reference bytes = bytes := rfl

def headerCopyTrace (pc sp target src dst : Addr) (count : Nat) : List InstructionObservation :=
  ⟨pc, target, sp, sp, []⟩ ::
    copyObservations sp (pc + 4#64) (Discv5.Copy.ARM64.callTrace target dst src count)

theorem Entry.header_copy {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {off : Nat} {next : Instr} {src dst : Region}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (pc : t.pc = base + BitVec.ofNat 64 off) (fit : off + 4 < 644)
    (decoded : decodeAt (fun addr => program addr calls) off =
      some (.bl (copy - (base + BitVec.ofNat 64 off))))
    (cont : decodeAt (fun addr => program addr calls) (off + 4) = some next)
    (wrapper : (program base calls).CodeLoaded t.mem)
    (copyCode : (Discv5.Copy.ARM64.program copy).CodeLoaded t.mem)
    (running : t.status = .Running) (stack : t.sp.toNat % 16 = 0)
    (srcAccess : Readable t.mem src) (dstAccess : Writable t.mem dst)
    (args : t.readReg64 .x0 = dst.base ∧ t.readReg64 .x1 = src.base ∧
      size t = dst.bytes ∧ src.bytes = dst.bytes)
    (apart : src.Disjoint dst)
    (srcHeld : ∀ p, src.Contains p → (scope base copy ctr loadBE s packet.size).protected p)
    (dstHeld : ∀ p, dst.Contains p → (scope base copy ctr loadBE s packet.size).exclusive p) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 5 * dst.bytes + 5 ∧ CopyResult copy t out src dst ∧
      (∀ e ∈ events, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      events = headerCopyTrace t.pc t.sp copy src.base dst.base dst.bytes := by
  let u := called t copy
  have first := call_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) pc (by omega) decoded wrapper running
  have regs : destination u = dst.base ∧ source u = src.base ∧ size u = dst.bytes :=
    ⟨args.1, args.2.1, args.2.2.1⟩
  have lr : u.readReg64 .lr = base + BitVec.ofNat 64 (off + 4) := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have resume : (program base calls).fetch (u.readReg64 .lr) = some next :=
    fetch_at (s := u.setPC (u.readReg64 .lr)) lr (by omega) cont
  have linkedEntry : Discv5.Copy.ARM64.Entry u := by
    refine copy_actual_entry _ wrapper resume copyCode running stack ?_ ?_ ?_ ?_ ?_
    · simpa only [regs.2.1, regs.2.2, ← args.2.2.2] using srcAccess
    · simpa only [regs.1, regs.2.2] using dstAccess
    · intro h
      exact placed _ ⟨h, lr ▸ (caller_region_contains_offset (imageRegion base)
        (span_valid entry.wrapperImage) _ fit)⟩
    · rintro p ⟨code, h⟩
      rw [regs.1, regs.2.2] at h
      exact entry.exclusive p (dstHeld p h) (.inr (.inr (.inr (.inr (.inr (.inl code))))))
    · rw [regs.1, regs.2.1, regs.2.2]
      rintro p ⟨read, write⟩
      exact apart p ⟨by cases src; rw [← args.2.2.2] at read; exact read, by cases dst; exact write⟩
  obtain ⟨out, _, native, done, run, cost, saved, ptr, result, acts, frame, _, trace⟩ :=
    copy_call (base := base) (ctr := ctr) (loadBE := loadBE) (calls := calls)
      linkedEntry (permission := scope base copy ctr loadBE s packet.size)
      (fun _ h => .inl (.inr (.inr (.inr (.inr (.inr (.inl (within_region (span_valid copyCode) h))))))))
      (fun p h => srcHeld p (within_region srcAccess.valid (by rwa [regs.2.1, regs.2.2, ← args.2.2.2] at h)))
      (fun p h => dstHeld p (within_region dstAccess.valid (by rwa [regs.1, regs.2.2] at h)))
  refine ⟨out, _, first.append run, ?_, ⟨done.2.1, done.2.2, saved, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.length_append]
    change 1 + native.length ≤ _
    rw [regs.2.2] at cost
    omega
  · rwa [regs.1, regs.2.2] at ptr
  · rw [regs.1, regs.2.1, regs.2.2, copy_reference_identity] at result
    simpa only [args.2.2.2] using result
  · intro p outside
    exact frame p (fun h => outside (within_region dstAccess.valid (by rwa [regs.1, regs.2.2] at h)))

  · intro e included
    rcases List.mem_cons.mp included with hit | tail
    · subst e
      have baseValid : (imageRegion base).Valid := span_valid wrapper
      refine ⟨?_, ?_, fun _ dead => dead, fun _ dead => dead⟩
      · intro p access
        simp only [observedAccessEvent, instructionObservation, Crypto.ARM64.Imported.dataAccesses,
          List.not_mem_nil, false_and, exists_false, or_false] at access
        obtain ⟨i, h, rfl⟩ := access
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have inside := caller_region_contains_offset (imageRegion base) baseValid (off + i)
          (by change off + i < 644; omega)
        exact .inl (.inr (.inr (.inr (.inr (.inl inside)))))
      · intro p access
        simp [observedAccessEvent, instructionObservation, Crypto.ARM64.Imported.dataAccesses] at access
    · exact acts e tail
  · rw [Discv5.MessageDecrypt.ARM64.branch_trace, trace, regs.1, regs.2.1, regs.2.2]
    rfl

private theorem copy_byte (m : Memory) (ptr : Addr) (n i : Nat) (inside : i < n) :
    (readBytes m ptr n)[i]'(by rwa [Discv5.Copy.ARM64.readBytes_length]) =
      m.read8 (ptr + BitVec.ofNat 64 i) := by
  induction n generalizing ptr i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      simp only [readBytes, List.getElem_cons_succ]
      refine (ih (ptr + 1#64) i (by omega)).trans ?_
      rw [Nat.add_comm i 1, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem CopyResult.bytes {target : Addr} {s t : State} {src dst : Region} {payload : List UInt8}
    (result : CopyResult target s t src dst) (source : Bytes s.mem src.base payload)
    (count : src.bytes = payload.length) : Bytes t.mem dst.base payload := by
  have lengths := congrArg List.length result.data
  simp only [Discv5.Copy.ARM64.readBytes_length] at lengths
  intro i hi
  have inSrc : i < src.bytes := by rwa [count]
  have inDst : i < dst.bytes := lengths.symm ▸ inSrc
  have left : i < (readBytes t.mem dst.base dst.bytes).length := by
    rwa [Discv5.Copy.ARM64.readBytes_length]
  have right : i < (readBytes s.mem src.base src.bytes).length := by
    rwa [Discv5.Copy.ARM64.readBytes_length]
  have byte := congrArg (fun bytes : List (BitVec 8) => bytes[i]!) result.data
  change (readBytes t.mem dst.base dst.bytes)[i]! = (readBytes s.mem src.base src.bytes)[i]! at byte
  rw [getElem!_pos (readBytes t.mem dst.base dst.bytes) i left,
    getElem!_pos (readBytes s.mem src.base src.bytes) i right] at byte
  exact (copy_byte _ _ _ _ inDst).symm.trans (byte.trans ((copy_byte _ _ _ _ inSrc).trans (source i hi)))

theorem CopyResult.reg {target : Addr} {s t : State} {src dst : Region} (result : CopyResult target s t src dst)
    (i : Fin 31) (nonvolatile : 4 ≤ i.val) (notLink : i.val ≠ 30) :
    t.readReg64 (.gpr i.val) = s.readReg64 (.gpr i.val) := by
  have ne (n : Nat) (nLt : n < 4 ∨ n = 30) : BitVec.ofNat 5 i.val ≠ BitVec.ofNat 5 n := by
    intro same
    have eq := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at eq
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), Nat.mod_eq_of_lt (by omega)] at eq
    omega
  have h := congrArg (fun v : State => v.readReg64 (.gpr i.val)) result.preserved
  simpa [kept, called, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 30 (by decide)] using h

end Discv5.PacketDecode.ARM64
