import ImportedProofs.Secp256k1Sign.StepBudgetDataX86_64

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

open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)

def savedRows : List (GPR × Nat) → Word → ReadRows
  | [], _ => [some []]
  | _ :: tail, sp => some [⟨true,sp-8,8⟩] :: savedRows tail (sp-8)

def saveRows (sp : Word) := savedRows saveSlots sp ++ List.replicate 6 (some [])

private theorem push_rows (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    cursorData (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩]) s =
      savedRows slots s.regs.rsp := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons,List.cons_append,cursorData,call_push_step s slot live]
    rw [ih _ (show (saveRegister s slot).ms = none from live)]
    rfl

theorem save_rows (h : Begin l A base s) :
    cursorData prepare s = saveRows s.regs.rsp := by
  rw [prepare,cursorData_append]
  exact congrArg (fun a => a ++ List.replicate 6 (some [])) (push_rows saveSlots s h.live)

end Discv5.Step.X86_64
