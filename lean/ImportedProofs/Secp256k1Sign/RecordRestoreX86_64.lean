import ImportedProofs.Secp256k1Sign.RecordFinishX86_64
import ImportedProofs.Secp256k1Sign.RecordExitX86_64
import Proofs.Discv5IDVerifyX86SavedMemory

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

open X86
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.IDVerify.X86_64 (entered_saved_slots entered_return_slot)
variable {s v : Cpu}

def Saved (s v : Cpu) :=
  ∀ i < 56, v.mem.read (savedBase s + BitVec.ofNat 64 i) =
    (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 i)

theorem Saved.slots (h : Saved s v) (live : s.ms = none) :
    v.mem.readSize .q (s.regs.get .rsp) = returnPC s ∧
    ∀ i : Fin 6, v.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
  have word (offset : Nat) (within : offset + 8 ≤ 56) :
      v.mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) =
        (execute IDVerify.X86_64.entry s).mem.readSize .q (savedBase s + BitVec.ofNat 64 offset) := by
    rw [(IDVerify.X86_64.entry_effect s live).memory]
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h _ (by omega)
  have link := word 48 (by decide)
  have address : savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp := by unfold savedBase;bv_omega
  rw [address] at link
  have within : ∀ j : Fin 6, savedOffset j + 8 ≤ 56 := by decide +kernel
  exact ⟨link.trans (entered_return_slot s live),
    fun i => (word (savedOffset i) (within i)).trans (entered_saved_slots s live i)⟩

theorem ExitPoint.restore (endpt : ExitPoint s.rip (statePtr s) (workPtr s) x sk (byteView s.mem) v)
    (live : s.ms = none) (target : canonical (returnPC s) = true) (kept : Saved s v) :
    let out := execute leave v
    Returned s v out ∧ EndResult (byteView s.mem) (byteView out.mem) (statePtr s) out.regs.rax x sk := by
  obtain ⟨link,slots⟩ := kept.slots live
  have ran := leave_effect s v endpt.live target endpt.stack link slots
  refine ⟨ran,?_⟩
  have rc : (execute leave v).regs.rax = v.regs.rax := ran.status
  rw [ran.memory,rc];exact endpt.result

end Discv5.RecordBuild.X86_64
