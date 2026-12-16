import ImportedProofs.Discv5PacketEncode.ARM64ScheduleEnd
import ImportedProofs.Discv5PacketEncode.ARM64BlockEnd
import ImportedProofs.Discv5PacketEncode.ARM64WirePair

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

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


variable {peer : Peer (packetScope l f text)} {tick : Nat} {t u : State}

theorem MaskExecution.unique {events events'}
    (sizes : Buffers l i a)
    (one : MaskExecution base p calls l f i a text peer tick s events t)
    (two : MaskExecution base p calls l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,path,_,trace,_⟩ := one
  obtain ⟨_,_,_,path',_,trace',_⟩ := two
  have same := trace.public_events trace' sizes sizes rfl
  subst events'
  exact ⟨same_linked_end path path' rfl,rfl⟩

theorem SealExecution.unique {events events'}
    (one : SealExecution base p calls l f i a text peer tick s events t)
    (two : SealExecution base p calls l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,path,_,trace,_⟩ := one
  obtain ⟨_,_,_,path',_,trace',_⟩ := two
  have same := trace.public_events trace' rfl rfl
  subst events'
  exact ⟨same_linked_end path path' rfl,rfl⟩

theorem PublicationRun.unique {tr tr' : PublicationTrace}
    (sizes : Buffers l i a)
    (one : PublicationRun base p calls l f i a text peer tick s tr t)
    (two : PublicationRun base p calls l f i a text peer tick s tr' u) : t = u := by
  obtain ⟨_,_,_,_,mask,iv,h,branch,rest⟩ := one
  obtain ⟨_,_,_,_,mask',iv',h',branch',rest'⟩ := two
  obtain ⟨same,events⟩ := mask.unique sizes mask'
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

end Discv5.PacketEncode.ARM64
