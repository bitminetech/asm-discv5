import ImportedProofs.Secp256k1LiftX.X86_64.FieldStep
import ImportedProofs.Secp256k1LiftX.X86_64.Initialize

namespace Discv5.Imported.Secp256k1LiftX.X86_64

set_option maxRecDepth 12000

open X86
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.X25519.Mul.X86_64 (writes_byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def workingStack (s : Cpu) : Region := regionSlice (stackReserve s) 0 384

def xOutput (s : Cpu) : Region := regionSlice (outputRegion s) 0 32

def PreserveFrame (s t u : Cpu) : Prop :=
  ∀ p, ¬(workingStack s).Contains p → ¬(xOutput s).Contains p → u.mem.read p = t.mem.read p

theorem PreserveFrame.trans {s t u v : Cpu} (prior : PreserveFrame s t u)
    (later : PreserveFrame s u v) : PreserveFrame s t v :=
  fun p stack output => (later p stack output).trans (prior p stack output)

theorem Invocation.working_slice {s : Cpu} {a : Authority} (h : Invocation s a)
    (off size : Nat) (fit : off + size ≤ 384) (p : Val)
    (inside : (regionSlice (stackReserve s) off size).Contains p) : (workingStack s).Contains p := by
  have sliced : regionSlice (workingStack s) off size = regionSlice (stackReserve s) off size := by
    simp [workingStack, regionSlice]
  rw [← sliced] at inside
  exact regionSlice_inside _ _ _
    (regionSlice_valid (stackReserve s) 0 384 h.stackRead.extent (by change 384 ≤ 432; decide)) fit p inside

theorem FieldOutcome.preservesFrame {s t : Cpu} {a : Authority} {site : CallSite}
    (h : Invocation s a) (run : FieldOutcome site s t a)
    (result : ∀ p, (site.resultRegion s).Contains p →
      (workingStack s).Contains p ∨ (xOutput s).Contains p) :
    PreserveFrame s t (site.afterField t) := by
  intro p awayStack awayOut
  apply run.stable p (fun hit => awayStack (h.working_slice 128 56 (by decide) p hit))
  intro hit
  exact (result p hit).elim awayStack awayOut

theorem Invocation.local_keeps_byte {s t u : Cpu} {a : Authority} {ws off len}
    (h : Invocation s a) (ctx : BodyContext s t) (write : LocalWrite t u (BitVec.ofNat 64 off) ws len)
    (fit : 184 + off + 32 ≤ 432) (p : Val)
    (outside : ¬ (regionSlice (stackReserve s) (184 + off) 32).Contains p) :
    u.mem.read p = t.mem.read p := by
  let slot := regionSlice (stackReserve s) (184 + off) 32
  have extent := regionSlice_valid (stackReserve s) (184 + off) 32 h.stackRead.extent fit
  have base : slot.base = t.regs.get .rsp + BitVec.ofNat 64 off := by
    change (regionSlice (stackReserve s) (184 + off) 32).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by omega : 184 + off ≤ 432), ctx.stack]
    change s.regs.get .rsp - BitVec.ofNat 64 (432 - (184 + off)) = _
    have offset : 432 - (184 + off) + off = 248 := by omega
    have word := congrArg (BitVec.ofNat 64) offset
    rw [BitVec.ofNat_add] at word
    bv_omega
  have distance := caller_outside_delta slot extent p outside
  rw [base] at distance
  change 32 ≤ _ at distance
  have byte : (byteView u.mem).read8 p = (byteView t.mem).read8 p := by
    rw [write.memory, writes_byteView]
    unfold Arm64.Memory.read8
    rw [writeWords_outside _ _ _ 4 p distance]
  simpa only [Crypto.X86_64.byteView_read] using byte

theorem Invocation.local_keeps_output {s t u : Cpu} {a : Authority} {ws off len}
    (h : Invocation s a) (ctx : BodyContext s t) (write : LocalWrite t u (BitVec.ofNat 64 off) ws len)
    (fit : 184 + off + 32 ≤ 432) (p : Val) (output : (outputRegion s).Contains p) :
    u.mem.read p = t.mem.read p := by
  exact h.local_keeps_byte ctx write fit p (fun hit => h.stackOutput p
    ⟨regionSlice_inside (stackReserve s) (184 + off) 32 h.stackRead.extent fit p hit, output⟩)

theorem Invocation.local_preservesFrame {s t u : Cpu} {a : Authority} {ws off len}
    (h : Invocation s a) (ctx : BodyContext s t) (write : LocalWrite t u (BitVec.ofNat 64 off) ws len)
    (fit : 184 + off + 32 ≤ 384) : PreserveFrame s t u := by
  intro p stack _
  exact h.local_keeps_byte ctx write (by omega) p
    (fun hit => stack (h.working_slice _ _ fit p hit))

theorem Invocation.initial_preservesFrame {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) : ∀ p, ¬(workingStack s).Contains p →
      (initialized s).mem.read p = (pushedMemory s 6).read p := by
  have entry := enter_effect s h.live
  have target : canonical ((execute enterCode s).rip + 529#64) = true := by
    rw [entry.pc, BitVec.add_assoc]
    exact h.near 0x234 (by change _ < 0x14e8; decide)
  have tagMem : (tagged s).mem = (pushedMemory s 6) :=
    (tag_dispatch _ entry.live target).2.2.2.2.1.trans entry.memory
  obtain ⟨pc, _, ctx, _⟩ := h.run_tag
  rw [if_pos tag] at pc
  have near : canonical ((tagged s).rip + 510#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact h.near 0x234 (by change _ < 0x14e8; decide)
  have parseMem : (checked s).mem = pushedMemory s 6 :=
    (coordinate_dispatch _ ctx.live near).2.2.1.trans tagMem
  obtain ⟨_, _, _, ready, _⟩ := h.run_coordinate tag
  have write := input_store (checked s) ready.live
  intro p stack
  let slot := regionSlice (stackReserve s) 184 32
  have extent := regionSlice_valid (stackReserve s) 184 32 h.stackRead.extent
    (by change 216 ≤ 432; decide)
  have base : slot.base = (checked s).regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 32).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ready.stack]
  have distance := caller_outside_delta slot extent p
    (fun hit => stack (h.working_slice 184 32 (by decide) p hit))
  rw [base] at distance
  change 32 ≤ _ at distance
  have byte : (byteView (initialized s).mem).read8 p = (byteView (pushedMemory s 6)).read8 p := by
    rw [show (initialized s).mem = _ from write.memory, writes_byteView]
    simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    unfold Arm64.Memory.read8
    rw [writeWords_outside _ _ _ 4 p distance, parseMem]
  simpa only [Crypto.X86_64.byteView_read] using byte

end Discv5.Imported.Secp256k1LiftX.X86_64
