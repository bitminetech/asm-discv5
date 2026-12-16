import ImportedProofs.Discv5PacketEncode.X86_64AfterSeal

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem between_ciphers (proof : Equal Copy.X86_64.requirements)
    (w : Workspace l f i text) (sizes : Buffers l i a) (arch : f.isa = .x86_64)
    (rel : Relocations base p calls)
    (canon : ∀ k, canonical (sitePC base k) = true)
    (start : AtBody base p calls g l f i a text 115 s) (masked : Masked (byteView s.mem) l f i a) :
    ∃ first mid second tail third t,
      SupplyBlock base p calls g l f i a .iv s first mid ∧ SupplyBlock base p calls g l f i a .masked mid second tail ∧
      DecisionRun base p calls g l f i a tail third t ∧
      Ambient s t ∧ ReturnFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ((i.flag = 1 ∧ AtBody base p calls g l f i a text 144 t ∧ Outputs (byteView t.mem) l i a) ∨
       (i.flag ≠ 1 ∧ AtBody base p calls g l f i a text 134 t ∧ TailPointer t l f i a ∧
        SealReady (byteView t.mem) l f i a)) := by
  obtain ⟨first,mid,second,tail,iv,header,saved,ptr,h₁,f₁,partialWire⟩ :=
    after_mask proof w sizes arch rel start masked
  obtain ⟨write,next,point,h₂,f₂,wire⟩ :=
    keep_tail w sizes arch rel saved ptr partialWire
  obtain ⟨ops,t,branch,trace,h₃,f₃,result⟩ :=
    choose_seal w sizes arch rel canon next point wire
  exact ⟨first,mid,second,tail,_,t,iv,header,
    ⟨saved.pc,saved.regs,saved.stack,write.append branch,by rw [trace]; rfl⟩,
    (h₁.trans h₂).trans h₃,(f₁.toReturnFrame.join f₂).join f₃.toReturnFrame,result⟩

end Discv5.PacketEncode.X86_64
