import ImportedProofs.Discv5PacketEncode.RISCV64ScheduleEnd
import ImportedProofs.Discv5PacketEncode.RISCV64BlockEnd
import ImportedProofs.Discv5PacketEncode.RISCV64WirePair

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


variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {t u : Machine}

theorem MaskExecution.unique {events events'}
    (one : MaskExecution linked p base stop l f i a text peer tick s events t)
    (two : MaskExecution linked p base stop l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,_,_,trace,_,_,_,_,path,_⟩ := one
  obtain ⟨_,_,_,_,_,trace',_,_,_,_,path',_⟩ := two
  have same := trace.public_events trace' rfl
  subst events'
  exact ⟨same_peer_end path path',rfl⟩

theorem SealExecution.unique {events events'}
    (one : SealExecution linked p base stop l f i a text peer tick s events t)
    (two : SealExecution linked p base stop l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,_,_,trace,_,_,_,_,path,_⟩ := one
  obtain ⟨_,_,_,_,_,trace',_,_,_,_,path',_⟩ := two
  have same := trace.public_events trace' rfl rfl
  subst events'
  exact ⟨same_peer_end path path',rfl⟩

theorem PublicationRun.unique {tr tr' : PublicationTrace}
    (one : PublicationRun linked p base stop l f i a text peer tick s tr t)
    (two : PublicationRun linked p base stop l f i a text peer tick s tr' u) : t = u := by
  obtain ⟨_,_,_,_,mask,iv,h,branch,rest⟩ := one
  obtain ⟨_,_,_,_,mask',iv',h',branch',rest'⟩ := two
  obtain ⟨same,events⟩ := mask.unique mask'
  cases same
  cases iv.unique iv'
  cases h.unique h'
  cases branch.unique branch'
  rcases rest with ⟨who,_,done⟩ | ⟨non,_,_,_,_,sealedRun,last⟩ <;>
    rcases rest' with ⟨who',_,done'⟩ | ⟨non',_,_,_,_,sealedRun',last'⟩
  · exact done.symm.trans done'
  · exact False.elim (non' who)
  · exact False.elim (non who')
  · rw [events] at sealedRun
    cases (sealedRun.unique sealedRun').1
    exact last.unique last'

end Discv5.PacketEncode.RISCV64
