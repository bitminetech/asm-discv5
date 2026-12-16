import ImportedProofs.Discv5PacketEncode.RISCV64Permitted
import ImportedProofs.Discv5PacketEncode.RISCV64Contract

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

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


def PublicationTrace.Loans (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop)
    (tr : PublicationTrace) :=
  tr.iv.childKey.Permitted l f text ∧
  tr.header.childKey.Permitted l f text ∧
  ∀ events block, tr.body = some (events,block) → block.childKey.Permitted l f text

def History.Loans (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) :
    History → Prop
  | .failed _ => True
  | .written tr =>
      (∀ b ∈ tr.clear, b.childKey.Permitted l f text) ∧
      tr.plain.childKey.Permitted l f text ∧ tr.wire.Loans l f text

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {t : Machine}

theorem PublicationRun.loans {tr h total}
    (w : Workspace l f i text)
    (ok : l.Correct i (.write h total)) (sizes : Buffers l i a)
    (run : PublicationRun linked p base stop l f i a text peer tick s tr t) :
    tr.Loans l f text := by
  obtain ⟨_,_,_,_,_,iv,header,_,rest⟩ := run
  refine ⟨iv.permitted w ok sizes,header.permitted w ok sizes,?_⟩
  intro events block someBody
  rcases rest with ⟨_,empty,_⟩ | ⟨_,_,_,_,body,_,last⟩
  · rw [empty] at someBody
    cases someBody
  · have same := (Prod.mk.inj (Option.some.inj (someBody.symm.trans body))).2
    rw [same]
    exact last.permitted w ok sizes

theorem Execution.loans {tr}
    (entry : Entry linked p base l f i text s)
    (run : Execution linked p base l f i text peer tick s tr t) :
    tr.Loans l f text := by
  cases tr with
  | failed => trivial
  | written tr =>
    obtain ⟨a,ok,choice,_,_,_,_,header,plain,wire,_⟩ := run
    have zero : (l.statusChoice i).status = 0 := by rw [choice]; rfl
    have host := (entry.host zero).words.host.current
    have sizes := buffer_sizes entry.w.valid ok
    have correct := entry.w.valid.check
    rw [choice] at correct
    refine ⟨header_permitted entry.w correct host.literal host.mapped ?_ header,
      plain.permitted entry.w correct sizes,wire.loans entry.w correct sizes⟩
    obtain ⟨_,_,_,_,_,_,_,record⟩ := correct
    exact fun _ mem => record_in_header mem record

end Discv5.PacketEncode.RISCV64
