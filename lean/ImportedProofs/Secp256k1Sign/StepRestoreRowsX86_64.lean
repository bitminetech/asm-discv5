import ImportedProofs.Secp256k1Sign.StepAdvancesX86_64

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

open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction release_step pop_step restoreSlot)

def popRows : List (GPR × Nat) → Word → ReadRows
  | [], sp => [some [⟨false,sp,8⟩]]
  | _ :: tail, sp => some [⟨false,sp,8⟩] :: popRows tail (sp+8)

private theorem pop_rows (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (nonStack : ∀ item ∈ slots, item.1 ≠ .rsp) :
    cursorData (slots.map popInstruction ++ [⟨.ret,1⟩]) s =
      popRows slots (s.regs.get .rsp) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    have ptr : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      simp only [restoreSlot,Regs.get_set_ne _ _ _ _ (nonStack slot (by simp)),Regs.get_set_same]
    simp only [List.map_cons,List.cons_append,cursorData,pop_step s slot live]
    rw [ih _ (show (restoreSlot s slot).ms = none from live)
      (fun a hit => nonStack a (List.mem_cons_of_mem _ hit)),ptr]
    rfl

def restoreRows (p : Word) : ReadRows := some [] :: popRows returnSlots (p + 24)

theorem restore_data (live : t.ms = none) : cursorData leaveOps t = restoreRows t.regs.rsp := by
  change cursorData (⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩ ::
    (returnSlots.map popInstruction ++ [⟨.ret,1⟩])) t = _
  rw [cursorData,release_step _ _ _ live,pop_rows _ _ (by exact live) (by decide +kernel)]
  rfl

end Discv5.Step.X86_64
