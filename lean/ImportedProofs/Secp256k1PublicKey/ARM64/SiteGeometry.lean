import ImportedProofs.Secp256k1PublicKey.ARM64.PreparedEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Secp256k1PointMul.ARM64 (scopeAt stack destination)

structure PreparedSite (base : Addr) (initial decision : State) where
  grants : PrepareMemory decision
  effect : PrepareEffects decision
  pc : (runDecoded prepareMul decision).pc = base + BitVec.ofNat 64 mulCall
  push : (execute mulBranch (runDecoded prepareMul decision)).mem = (runDecoded prepareMul decision).mem
  sp : (runDecoded prepareMul decision).sp = initial.sp - 384#64
  childStack : stack (execute mulBranch (runDecoded prepareMul decision)) =
    stackRegion (initial.sp - 384#64) 928
  childOutput : destination (execute mulBranch (runDecoded prepareMul decision)) =
    ⟨initial.sp - 384#64 + BitVec.ofNat 64 128, 96⟩

private theorem call_x0 (s : State) : (execute mulBranch s).readReg64 .x0 = s.readReg64 .x0 := by
  simp [mulBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 16000 in
def PreparedEntry.site {base : Addr} {s t : State} (entry : EntryMemory base s)
    (h : PreparedEntry base s) (d : Dispatched base s t) (valid : validScalar (scalarOf s)) :
    PreparedSite base s t := by
  have resources := h.preparation.resources entry d valid
  have grants := resources.effects.1
  have effects := resources.effects.2
  have prepared := prepare_effect t resources.aligned grants
  have selected : t.pc = base + 0x74#64 := by
    unfold scalarOf at valid
    rw [d.pc, if_pos valid]
  let site := runDecoded prepareMul t
  have pc : site.pc = base + BitVec.ofNat 64 mulCall := by
    rw [show site.pc = _ from prepared.pc, selected]
    simp [mulCall, BitVec.add_assoc]
  have called := mul_branch base site pc
  have sp := prepared.stack.trans d.stack
  refine ⟨grants, effects, pc, called.2.2.1, sp, ?_, ?_⟩
  · rw [stack, called.2.2.2, sp]
    rfl
  · rw [destination, call_x0, prepared.dst, d.stack]

theorem PreparedSite.exclusive_inside {base : Addr} {s t : State} (ready : PreparedSite base s t)
    (available : 1312 ≤ s.sp.toNat) (p : Addr)
    (hit : (scopeAt (mulBase base) (execute mulBranch (runDecoded prepareMul t))).exclusive p) :
    (completeStack s).Contains p := by
  change (stack _).Contains p ∨ (destination _).Contains p at hit
  rw [ready.childStack, ready.childOutput, childStackSlice s (by decide : 928 ≤ 928)] at hit
  rcases hit with left | right
  · exact regionSlice_inside _ (928 - 928) 928 (stackRegion_valid _ _ available) (by change 928 ≤ 1312; decide) p left
  · exact localSlotContains available (offset := 128) (size := 96) (by decide) p right

end Discv5.Imported.Secp256k1PublicKey.ARM64
