import Proofs.Discv5DeriveKeysARM64Borrow
import ImportedProofs.Discv5HKDFExtract.ARM64
import ImportedProofs.Discv5HKDFExpand.ARM64

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (routineAddress)
open Crypto.HKDFSHA256.ARM64 (extract expand extractCallee extractStack)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def hmacBase (layout : LinkLayout) (s : State) :=
  s.pc + (BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset)

variable {s u : State} {layout : LinkLayout} {secret : ByteArray}

theorem ExtractSite.address (e : ExtractSite layout s u secret) :
    u.pc = routineAddress (hmacBase layout s) extract := by
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, BitVec.sub_add_cancel]
  rfl

theorem ExpandSite.address (e : ExpandSite layout s u secret) :
    u.pc = routineAddress (hmacBase layout s) expand := by
  have delta : BitVec.ofInt 64 (expandOffset layout) =
      BitVec.ofInt 64 (extractOffset layout) - BitVec.ofInt 64 extract.offset +
        BitVec.ofInt 64 expand.offset := by cases layout <;> decide +kernel
  rw [e.pc, hmacBase, routineAddress, BitVec.add_assoc, ← delta]
  rfl

structure AtHMAC (base : Address) (s v : State) (secret : ByteArray) : Prop where
  pc : v.pc = routineAddress base Crypto.HMACSHA256.ARM64.entry
  stack : v.sp = frameSP s - 16#64
  link : v.readReg64 .lr = routineAddress base extract + 12#64
  saltPtr : v.readReg64 .x0 = workspace s + 64#64
  pointPtr : v.readReg64 .x1 = workspace s
  scratchPtr : v.readReg64 .x2 = workspace s + 152#64
  prkPtr : v.readReg64 .x3 = workspace s + 312#64
  data : ExtractData v.mem (workspace s) (inputs s) secret
  outside : ∀ p, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains p →
    v.mem.cells p = s.mem.cells p
  live : v.status = .Running
  progress : Forward s.mem v.mem

theorem ExtractSite.same (e : ExtractSite layout s u secret) (base p : Address)
    (separate : 16 ≤ (p - (frameSP s - 16#64)).toNat) :
    (extractCallee base u).mem.cells p = u.mem.cells p := by
  change (Crypto.HKDFSHA256.ARM64.extractSaved u).cells p = _
  rw [Crypto.HKDFSHA256.ARM64.extractSaved, extractStack, e.stack,
    write64_cells_outside, write64_cells_outside]
  all_goals bv_omega

theorem ExtractSite.hmac (e : ExtractSite layout s u secret) (h : Layout s) (base : Address) :
    AtHMAC base s (extractCallee base u) secret := by
  have preserved : Retains u.mem (extractCallee base u).mem (workspace s) 0 752 := by
    apply Retains.ofOutside (by decide)
    intro p _ high
    apply e.same
    unfold workspace at high
    bv_omega
  have outside (p : Address) (away : ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains p) :
      (extractCallee base u).mem.cells p = s.mem.cells p := by
    apply Eq.trans _ (e.outside p away)
    apply e.same
    have d := caller_outside_delta _ h.valid _ away
    change 2160 ≤ (p - (frameSP s - 1312#64)).toNat at d
    bv_omega
  have step : Forward u.mem (extractCallee base u).mem :=
    ((Forward.refl _).store _ _).store _ _
  exact ⟨rfl, congrArg (· - 16#64) e.stack, rfl, e.saltPtr, e.pointPtr,
    e.scratchPtr, e.prkPtr, e.data.keep preserved, outside, e.live, e.progress.trans step⟩

end Discv5.DeriveKeys.ARM64
