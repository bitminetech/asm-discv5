import ImportedProofs.Secp256k1Sign.StepScalarDataX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

def budgetRows (stack output : Word) (count : Nat) : ReadRows :=
  [some [],some [⟨false,output,8⟩],some [],some [],some [],some [],some [],some [⟨false,stack + 8,8⟩],some []].take count

private theorem slots_data (s : Cpu) (live : s.ms = none) :
    cursorData slotsCode s = [some [],some [⟨false,s.regs.rsp+8,8⟩],some []] := by
  have eq : (step shift s).regs.rsp = s.regs.rsp := by
    rw [(shift_effect s live).2.2.1.regs]
    rfl
  calc
    cursorData slotsCode s = [some [],some [⟨false,(step shift s).regs.rsp+8,8⟩],some []] := by
      simp [slotsCode,cursorData,shift,Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get]
    _ = _ := by rw [eq]

theorem budget_data (s : Cpu) (live : s.ms = none) (target : canonical (base+710) = true) :
    cursorData (capacityOps base s) s =
      budgetRows s.regs.rsp s.regs.r14 (capacityOps base s).length := by
  unfold capacityOps
  split
  next pc =>
    unfold budgetPath
    split
    · rw [capacity_data _ live]; rfl
    next hdr =>
      obtain ⟨first,_,k⟩ := header_effect pc live target
      rw [if_neg hdr] at first
      have f := (fixed_effect first k.live target).2.2
      split
      · rw [cursorData_append,capacity_data _ live]; rfl
      · rw [cursorData_append,cursorData_append,capacity_data _ live,
          Crypto.Poly1305.X86_64.execute_append,slots_data _ f.live,f.regs,k.regs]
        rfl
  · rfl

end Discv5.Step.X86_64
