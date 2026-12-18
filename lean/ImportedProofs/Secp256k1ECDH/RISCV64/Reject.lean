import ImportedProofs.Secp256k1ECDH.RISCV64.SavedFrame

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (Readable run)
open Crypto.X25519.Invert.RISCV64 (observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX.RISCV64 (fetchRegion stepBound)

structure Rejected (s out : CPU) : Prop where
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = if (peerPoint s).isSome then 4#64 else 5#64
  frame : ∀ p, ¬ (stack s).Contains p → out.mem.cells p = s.mem.cells p

def RejectedTrace (s out : CPU) (events : List (List Access)) : Prop :=
  ∃ t before, ValidationTrace s t before ∧ t.pc = s.pc + 0x2ec#64 ∧
    events = before ++ observations leaveFrame t ∧
    Replay (part (s.pc + 0x2ec#64) leaveBytes) t (observations leaveFrame t) out

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem Entry.reject {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x16f0#64) r).base
      (fetchRegion (s.pc + 0x16f0#64) r).bytes = true)
    (text : Text s.pc instructions s)
    (order : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    ∃ out events, RejectedTrace s out events ∧ Rejected s out ∧ events.length ≤ stepBound + 149 := by
  obtain ⟨body, before, trace, budget⟩ := h.validated table fetch text order
  obtain ⟨pc, sp, status⟩ := trace.rejected bad
  obtain ⟨u, _, path, ret, memory⟩ := trace.peerFrame
  have bodyText : Text s.pc instructions body := by
    have kept := text.kept path
    refine ⟨by rw [memory]; exact kept.loaded, kept.executable.align, ?_⟩
    rw [memory]; exact kept.executable.executable
  have read : Readable body.mem (stack s) := by
    rw [memory]
    exact Readable.replay h.stackRead path
  have tail := leave_replay bodyText pc (return_grants read sp)
  have result := leave_effect s body sp h.linkEven (fun i => by rw [memory]; exact h.lift_return_saved ret i)
  refine ⟨run leaveFrame body, before ++ observations leaveFrame body, ⟨body, before, trace, pc, rfl, tail⟩,
    ⟨result.pc, result.stack, result.restored, result.result.trans status, ?_⟩, ?_⟩
  · intro p away
    rw [result.memory, memory]
    exact h.lift_return_outside ret p away
  · rw [List.length_append]
    change before.length + 15 ≤ stepBound + 149
    omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
