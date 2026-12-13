import ImportedProofs.Secp256k1Verify.X86_64.PublicRange

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

private theorem store_trace {s t : Cpu} (ops : List (GPR × Val × Nat))
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (ops.map fun (r, off, width) => storeWord r off width) s =
      parentTrace (ops.map fun (r, off, width) => storeWord r off width) t := by
  have seen (u : Cpu) (r : GPR) (off : Val) (w : Nat) :
      (Image.parent.observes u (storeWord r off w)).getD [] = [⟨true,u.regs.get .rsp + off,8⟩] := by
    simp [storeWord,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
  induction ops generalizing s t with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨r,off,w⟩
    simp only [List.map_cons, parentTrace, seen, pc, sp]
    congr 1
    apply ih
    · rw [store_step _ _ _ _ liveS, store_step _ _ _ _ liveT]
      exact congrArg (· + BitVec.ofNat 64 w) pc
    · rw [store_step _ _ _ _ liveS, store_step _ _ _ _ liveT]
      exact sp
    · rw [store_step _ _ _ _ liveS]
      exact liveS
    · rw [store_step _ _ _ _ liveT]
      exact liveT

theorem store_scalar_public (off : Val) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (storeScalar off) s = parentTrace (storeScalar off) t :=
  store_trace [(.r8, off, 8), (.r9, off + 8#64, 8), (.r10, off + 16#64, 8),
    (.r11, off + 24#64, 8)] pc sp liveS liveT

end Discv5.Imported.Secp256k1Verify.X86_64
