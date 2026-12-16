import ImportedProofs.Discv5PacketEncode.ARM64AfterSeal

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem between_ciphers (proof : Equal Copy.ARM64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 117 s) (masked : Masked s.mem l f i a) :
    ∃ first mid second tail third t,
      SupplyBlock base p calls l f i a .iv s first mid ∧ SupplyBlock base p calls l f i a .masked mid second tail ∧
      DecisionRun base p calls l f i a tail third t ∧
      Ambient s t ∧ ReturnFrame l f text s.mem t.mem ∧
      ((i.flag = 1 ∧ AtBody base p calls l f i a text 147 t ∧ Outputs t.mem l i a) ∨
       (i.flag ≠ 1 ∧ AtBody base p calls l f i a text 136 t ∧ TailPointer t l f i a ∧
        SealReady t.mem l f i a)) := by
  obtain ⟨first,mid,second,tail,iv,header,saved,ptr,h₁,f₁,partialWire⟩ :=
    after_mask proof w sizes arch rel start masked
  obtain ⟨write,next,point,h₂,f₂,wire⟩ :=
    keep_tail w rel saved ptr partialWire
  obtain ⟨ops,t,branch,trace,h₃,f₃,result⟩ :=
    choose_seal w sizes arch rel next point wire
  exact ⟨first,mid,second,tail,_,t,iv,header,
    ⟨saved.pc,saved.regs,saved.stack,write.append branch,by rw [trace]; rfl⟩,
    (h₁.trans h₂).trans h₃,(f₁.toReturnFrame.join f₂).join f₃.toReturnFrame,result⟩

end Discv5.PacketEncode.ARM64
