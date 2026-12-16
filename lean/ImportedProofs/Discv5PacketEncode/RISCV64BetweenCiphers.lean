import ImportedProofs.Discv5PacketEncode.RISCV64AfterSeal

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem between_ciphers (proof : Equal Copy.RISCV64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (start : AtBody linked p base stop l f i a text 126 s) (masked : Masked (ramView p s) l f i a) :
    ∃ first mid second tail third t,
      SupplyBlock linked p base stop l f i a .iv s first mid ∧ SupplyBlock linked p base stop l f i a .masked mid second tail ∧
      DecisionRun linked p base stop l f i a tail third t ∧
      Ambient p s t ∧ ReturnFrame l f text (ramView p s) (ramView p t) ∧
      ((i.flag = 1 ∧ AtBody linked p base stop l f i a text 156 t ∧ Outputs (ramView p t) l i a) ∨
       (i.flag ≠ 1 ∧ AtBody linked p base stop l f i a text 145 t ∧ TailPointer t l f i a ∧
        SealReady (ramView p t) l f i a)) := by
  obtain ⟨first,mid,second,tail,iv,header,saved,ptr,h₁,f₁,partialWire⟩ :=
    after_mask proof w sizes arch start masked
  obtain ⟨write,next,point,h₂,f₂,wire⟩ :=
    keep_tail w saved ptr partialWire
  obtain ⟨ops,t,branch,trace,h₃,f₃,result⟩ :=
    choose_seal w sizes arch next point wire
  exact ⟨first,mid,second,tail,_,t,iv,header,
    ⟨saved.pc,saved.regs,saved.stack,write.append branch,by rw [trace]; rfl⟩,
    (h₁.trans h₂).trans h₃,(f₁.toReturnFrame.join f₂).join f₃.toReturnFrame,result⟩

end Discv5.PacketEncode.RISCV64
