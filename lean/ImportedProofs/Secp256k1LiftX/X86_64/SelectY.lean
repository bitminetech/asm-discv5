import ImportedProofs.Secp256k1LiftX.X86_64.DecodeY

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.PointLoad.X86_64 (slotWords parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

def correctParity (s : Cpu) : Prop := rootCandidate (coordinate s).value % 2 = (tagByte s).toNat % 2

instance (s : Cpu) : Decidable (correctParity s) := inferInstanceAs (Decidable (_ = _))

def selectedY (s : Cpu) : Nat :=
  let candidate := encodeMont prime (rootCandidate (coordinate s).value)
  if correctParity s then candidate else (prime - candidate) % prime

private theorem low_value (words : Words) : words.value % 2 = words.low.toNat % 2 := by
  unfold Words.value Crypto.P256.ModAdd.B
  omega

private theorem low_bit {a b : BitVec 64} : a.getLsbD 0 = b.getLsbD 0 ↔ a.toNat % 2 = b.toNat % 2 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  by_cases aOne : a.toNat % 2 = 1 <;> by_cases bOne : b.toNat % 2 = 1 <;>
    simp [aOne, bOne] <;> omega

theorem DecodedY.matches {s before t : Cpu} {a : Authority} (decoded : DecodedY s before t a) :
    matchingParity t ↔ correctParity s := by
  unfold matchingParity correctParity
  rw [low_bit, ← show (slotWords t 96).low = t.mem.readSize .q (t.regs.get .rsp + 96#64) from rfl,
    ← low_value, decoded.decoded, decoded.tag]
  change _ = ((tagByte s).setWidth 64).toNat % 2 ↔ _
  rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]

def selectedTrace {s : Cpu} {a : Authority} (c : SquarePower s a) (before decoded : Cpu) :=
  let gate := execute parityCode decoded
  let prefixEvents := decodedTrace c before ++ parentTrace parityCode decoded
  if correctParity s then prefixEvents
  else (prefixEvents ++ parentTrace storeZero gate) ++ CallSite.negate.fieldTrace (execute storeZero gate)

structure SelectedY (s before decoded t : Cpu) (a : Authority) : Prop where
  pc : t.rip = s.rip + 0x1eb#64
  context : BodyContext s t
  x : (readLimbs t.mem (s.regs.get .rdi)).value = encodeMont prime (coordinate s).value
  root : (slotWords t 64).value = selectedY s
  frame : ∀ p, ¬(workingStack s).Contains p → ¬(xOutput s).Contains p →
    t.mem.read p = (pushedMemory s 6).read p
  trace : ∃ c : SquarePower s a,
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (selectedTrace c before decoded) t ∧
    DecodedY s before decoded a ∧
    (¬correctParity s →
      (execute storeZero (execute parityCode decoded)).rip = s.rip + 0x1d1#64 ∧
      BodyContext s (execute storeZero (execute parityCode decoded)) ∧
      FieldOutcome .negate s (execute storeZero (execute parityCode decoded)) a)

attribute [local irreducible] CallSite.afterField readLimbs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem Invocation.select_y {s before t : Cpu} {a : Authority} (h : Invocation s a)
    (decoded : DecodedY s before t a) : ∃ out, SelectedY s before t out a := by
  let gate := execute parityCode t
  have target : canonical (t.rip + 86#64) = true := by
    rw [decoded.pc, BitVec.add_assoc]
    exact h.near 0x1eb (by change _ < 0x14e8; decide)
  obtain ⟨branch, mem, stack, output, table, live, regs⟩ := parity_gate t decoded.context.live target
  have ctx : BodyContext s gate := ⟨live, stack.trans decoded.context.stack,
    output.trans decoded.context.output, (regs .rbp (by decide)).trans decoded.context.input,
    table.trans decoded.context.table⟩
  obtain ⟨c, path, _, _, _, _⟩ := decoded.trace
  have toGate := h.restrict.run_local_exact path wrapper_checks.2.2.2.2.2.2.1 decoded.pc
    (h.restrict.parity_data decoded.context) live
  have gateRoot : (slotWords gate 64).value = encodeMont prime (rootCandidate (coordinate s).value) := by
    rw [slot_read, mem, stack, ← slot_read, decoded.root]
  by_cases same : correctParity s
  · have pc : gate.rip = s.rip + 0x1eb#64 := by
      rw [branch, if_pos (decoded.matches.mpr same), decoded.pc, BitVec.add_assoc]
      rfl
    exact ⟨gate, pc, ctx, by rw [mem, decoded.x], by rw [gateRoot, selectedY, if_pos same],
      (fun p w o => (congrArg (fun m : Mem => m.read p) mem).trans (decoded.frame p w o)), c,
      by simpa only [selectedTrace, if_pos same] using toGate, decoded, fun other => (other same).elim⟩
  · have pc : gate.rip = s.rip + 0x1a1#64 := by
      rw [branch, if_neg (fun match_ => same (decoded.matches.mp match_)), decoded.pc, BitVec.add_assoc]
      rfl
    let u := execute storeZero gate
    obtain ⟨ready, ctxU, frame, toU⟩ := h.write_zero toGate ctx pc
    have write := zero_store gate ctx.live
    let rootRegion := regionSlice (stackReserve s) 248 32
    have rootAddr : gate.regs.get .rsp + (64 : Val) = rootRegion.base := by
      change _ = (regionSlice (stackReserve s) 248 32).base
      rw [ctx.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    have keep : readLimbs u.mem rootRegion.base = readLimbs gate.mem rootRegion.base := by
      apply limbs_preserved rootRegion
        (regionSlice_valid (stackReserve s) 248 32 h.stackRead.extent (by change 280 ≤ 432; decide))
        (by change 32 ≤ 32; decide)
      intro p hit
      exact h.local_keeps_byte ctx (off := 160) write (by decide) p (fun other =>
        regionSlices_disjoint (stackReserve s) 248 32 344 32 h.stackRead.extent
          (by decide) (by change 376 ≤ 432; decide) p ⟨hit, other⟩)
    have rhs : (readLimbs u.mem (CallSite.negate.rightRegion s).base).value =
        encodeMont prime (rootCandidate (coordinate s).value) := by
      change (readLimbs u.mem rootRegion.base).value = _
      rw [keep, ← rootAddr, ← slot_read]
      exact gateRoot
    have zeroAddr : (CallSite.negate.leftRegion s).base = gate.regs.get .rsp + (160 : Val) := by
      change (regionSlice (stackReserve s) 344 32).base = _
      rw [ctx.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    have lhs : (readLimbs u.mem (CallSite.negate.leftRegion s).base).value = 0 := by
      rw [zeroAddr, local_readback write]
      decide +kernel
    have run : FieldOutcome .negate s u a := h.field_step .negate (by decide) ctxU ready toU
      (by rw [lhs]; exact prime_pos) (by rw [rhs]; exact Nat.mod_lt _ prime_pos)
    let out := CallSite.negate.afterField u
    have outAddr : out.regs.get .rsp + (64 : Val) = (CallSite.negate.resultRegion s).base := by
      change _ = (regionSlice (stackReserve s) 248 32).base
      rw [run.context.stack, stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      bv_omega
    have toOut := run.exactPath
    have stepFrame := run.preservesFrame h (fun p hit => .inl (h.working_slice 248 32 (by decide) p hit))
    refine ⟨out, run.next, run.context, ?_, ?_, ?_, c,
      by simpa only [selectedTrace, if_neg same] using toU.append toOut, decoded,
      fun _ => ⟨ready, ctxU, run⟩⟩
    · have wrote : readLimbs u.mem (s.regs.get .rdi) = readLimbs gate.mem (s.regs.get .rdi) :=
        limbs_preserved (outputRegion s) h.outputRead.extent (by change 32 ≤ 96; decide)
          (h.local_keeps_output ctx (off := 160) write (by decide))
      have preserve := run.keep_x h (regionSlice_inside (stackReserve s) 248 32 h.stackRead.extent
        (by change 280 ≤ 432; decide))
      rw [preserve, wrote, mem]
      exact decoded.x
    · rw [slot_read, outAddr, run.value, lhs, rhs, selectedY, if_neg same]
      rfl
    · intro p w o
      rw [(frame.trans stepFrame) p w o, mem]
      exact decoded.frame p w o

end Discv5.Imported.Secp256k1LiftX.X86_64
