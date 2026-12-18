import ImportedProofs.Discv5HandleMessage.RISCV64Lookup

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 6500
set_option maxHeartbeats 230000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

variable {xs : List EthLib.Serialization.Rlp.Item} {d : SendMessage.Input}
  {code : Address → Prop} {t : Machine}
  {trace : List Discv5.Model.MsgField.RISCV64.Observation}

theorem FieldArgs.progress (args : FieldArgs p l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.RISCV64.FieldMapping p s (Discv5.HandleMessage.table xs) code) :
    ∃ t trace, Discv5.Requirements.MsgField.RISCV64.Completed s t trace ∧
      trace.length ≤ Discv5.Requirements.MsgField.RISCV64.bound ∧ t.regs.get? .x10 = some (firstField l xs) := by
  have entry := args.enter v mapping
  obtain ⟨t,trace,run,limit⟩ := (links.field.termination (view p s) s _ entry).1
  exact ⟨t,trace,run,limit,args.returned links.field entry run⟩

theorem FieldArgs.outcome (args : FieldArgs p l (Discv5.HandleMessage.table xs) 0 s)
    (v : l.Valid d) (mapping : OnPong.RISCV64.FieldMapping p s (Discv5.HandleMessage.table xs) code)
    (run : Discv5.Requirements.MsgField.RISCV64.Completed s t trace) :
    t.regs.get? .x10 = some (firstField l xs) ∧
    t.mem = s.mem ∧ Discv5.Model.MsgField.RISCV64.Preserves s t ∧
    t.regs.get? .PC = some (Discv5.Model.MsgField.RISCV64.link s) := by
  have entry := args.enter v mapping
  have result := args.returned links.field entry run
  obtain ⟨ret,kept⟩ := links.field.abi (view p s) s _ _ _ entry run
  exact ⟨result,kept.memory,kept,ret⟩

end Discv5.HandleMessage.RISCV64
