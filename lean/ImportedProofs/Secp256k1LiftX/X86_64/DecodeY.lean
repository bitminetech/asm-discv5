import ImportedProofs.Secp256k1LiftX.X86_64.FinishReplay

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.PointLoad.X86_64 (slotWords parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def decodedTrace {s : Cpu} {a : Authority} (c : SquarePower s a) (before : Cpu) :=
  let gate := execute squareCode before
  ((rootTrace c ++ parentTrace squareCode before) ++ parentTrace storeOne gate) ++
    CallSite.decode.fieldTrace (execute storeOne gate)

structure DecodedY (s before t : Cpu) (a : Authority) : Prop where
  pc : t.rip = s.rip + 0x195#64
  context : BodyContext s t
  tag : t.regs.get .r12 = (tagByte s).zeroExtend 64
  decoded : (slotWords t 96).value = rootCandidate (coordinate s).value
  x : (readLimbs t.mem (s.regs.get .rdi)).value = encodeMont prime (coordinate s).value
  root : (slotWords t 64).value = encodeMont prime (rootCandidate (coordinate s).value)
  frame : ∀ p, ¬(workingStack s).Contains p → ¬(xOutput s).Contains p →
    t.mem.read p = (pushedMemory s 6).read p
  trace : ∃ c : SquarePower s a,
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (decodedTrace c before) t ∧
    SquareDecision s before (execute squareCode before) a ∧
    (execute storeOne (execute squareCode before)).rip = s.rip + 0x17b#64 ∧
    BodyContext s (execute storeOne (execute squareCode before)) ∧
    FieldOutcome .decode s (execute storeOne (execute squareCode before)) a

attribute [local irreducible] CallSite.afterField readLimbs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem Invocation.decode_y {s t : Cpu} {a : Authority} (h : Invocation s a)
    (sq : RootSquared s t a) (accepted : squareMatches (coordinate s).value) :
    ∃ out, DecodedY s t out a := by
  obtain ⟨decision, memory, rootWords⟩ := h.test_square sq
  let gate := execute squareCode t
  let u := execute storeOne gate
  obtain ⟨c, toGate⟩ := decision.trace
  obtain ⟨pc, ctx, frame, toU⟩ := h.write_one toGate decision.context (decision.accepted accepted)
  have write := one_store gate decision.context.live
  let rootRegion := regionSlice (stackReserve s) 248 32
  have gateRoot : (slotWords gate 64).value = encodeMont prime (rootCandidate (coordinate s).value) :=
    (congrArg Crypto.P256.ModAdd.Words.value rootWords).trans sq.root
  have gaddr : gate.regs.get .rsp + (64 : Val) = rootRegion.base := by
    change _ = (regionSlice (stackReserve s) 248 32).base
    rw [decision.context.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    bv_omega
  have rootKept : readLimbs u.mem rootRegion.base = readLimbs gate.mem rootRegion.base := by
    apply limbs_preserved rootRegion
      (regionSlice_valid (stackReserve s) 248 32 h.stackRead.extent (by change 280 ≤ 432; decide))
      (by change 32 ≤ 32; decide)
    intro p hit
    exact h.local_keeps_byte decision.context (off := 128) write (by decide) p (fun other =>
      regionSlices_disjoint (stackReserve s) 248 32 312 32 h.stackRead.extent
        (by decide) (by change 344 ≤ 432; decide) p ⟨hit, other⟩)
  have root : (readLimbs u.mem (CallSite.decode.leftRegion s).base).value =
      encodeMont prime (rootCandidate (coordinate s).value) := by
    change (readLimbs u.mem rootRegion.base).value = _
    rw [rootKept, ← gaddr, ← slot_read]
    exact gateRoot
  have addrOne : (CallSite.decode.rightRegion s).base = gate.regs.get .rsp + (128 : Val) := by
    change (regionSlice (stackReserve s) 312 32).base = _
    rw [decision.context.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    bv_omega
  have one : (readLimbs u.mem (CallSite.decode.rightRegion s).base).value = 1 := by
    rw [addrOne, local_readback write]
    decide +kernel
  have run : FieldOutcome .decode s u a := h.field_step .decode (by decide) ctx pc toU
    (by rw [root]; exact Nat.mod_lt _ prime_pos) (by rw [one]; decide +kernel)
  let out := CallSite.decode.afterField u
  have decode := run.exactPath
  have unchanged := run.preservesFrame h (fun p hit => .inl (h.working_slice 280 32 (by decide) p hit))
  have keepRoot := run.keeps_limbs rootRegion
    (regionSlice_valid (stackReserve s) 248 32 h.stackRead.extent (by change 280 ≤ 432; decide))
    (by change 32 ≤ 32; decide)
    (regionSlices_disjoint (stackReserve s) 128 56 248 32 h.stackRead.extent
      (by decide) (by change 280 ≤ 432; decide))
    (fun p pair => regionSlices_disjoint (stackReserve s) 248 32 280 32 h.stackRead.extent
      (by decide) (by change 312 ≤ 432; decide) p pair.symm)
  have stable := frame.trans unchanged
  refine ⟨out, run.next, run.context, run.parity.trans
    ((congrArg (fun regs : Regs => regs.get .r12) write.registers).trans decision.parity),
    ?_, ?_, ?_, ?_, c, toU.append decode, decision, pc, ctx, run⟩
  · have address : out.regs.get .rsp + (96 : Val) = (CallSite.decode.resultRegion s).base := by
      change _ = (regionSlice (stackReserve s) 280 32).base
      rw [run.context.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    rw [slot_read, address, run.value]
    change multiply (readLimbs u.mem (CallSite.decode.leftRegion s).base).value
      (readLimbs u.mem (CallSite.decode.rightRegion s).base).value = _
    rw [root, one]
    exact parity_operand _
  · have wrote : readLimbs u.mem (s.regs.get .rdi) = readLimbs gate.mem (s.regs.get .rdi) :=
      limbs_preserved (outputRegion s) h.outputRead.extent (by change 32 ≤ 96; decide)
        (h.local_keeps_output decision.context (off := 128) write (by decide))
    have preserve := run.keep_x h (regionSlice_inside (stackReserve s) 280 32 h.stackRead.extent
      (by change 312 ≤ 432; decide))
    rw [preserve, wrote, memory]
    exact sq.x
  · have addr : out.regs.get .rsp + (64 : Val) = rootRegion.base := by
      change _ = (regionSlice (stackReserve s) 248 32).base
      rw [run.context.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    rw [slot_read, addr, keepRoot]
    exact root
  · intro p inside output
    rw [stable p inside output, memory]
    exact sq.frame p inside output

end Discv5.Imported.Secp256k1LiftX.X86_64
