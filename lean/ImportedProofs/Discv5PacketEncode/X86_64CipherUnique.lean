import ImportedProofs.Discv5PacketEncode.X86_64ScheduleEnd
import ImportedProofs.Discv5PacketEncode.X86_64BlockEnd
import ImportedProofs.Discv5PacketEncode.X86_64WirePair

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

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


variable {peer : Peer (packetScope l f text)} {tick : Nat} {t u : Cpu}

theorem MaskExecution.unique {events events'}
    (sizes : Buffers l i a)
    (one : MaskExecution base p auth l f i a text peer tick s events t)
    (two : MaskExecution base p auth l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,path,_,trace,_⟩ := one
  obtain ⟨_,_,_,path',_,trace',_⟩ := two
  have same := trace.public_events trace' sizes sizes rfl
  subst events'
  exact ⟨same_ctr_end path path',rfl⟩

theorem SealExecution.unique {events events'}
    (one : SealExecution base p auth l f i a text peer tick s events t)
    (two : SealExecution base p auth l f i a text peer tick s events' u) :
    t = u ∧ events = events' := by
  obtain ⟨_,_,_,path,_,trace,_⟩ := one
  obtain ⟨_,_,_,path',_,trace',_⟩ := two
  have same := trace.public_events trace' rfl rfl
  subst events'
  exact ⟨same_linked_end path path',rfl⟩

theorem PublicationRun.unique {tr tr' : PublicationTrace}
    (sizes : Buffers l i a)
    (one : PublicationRun base p calls g auth l f i a text peer tick s tr t)
    (two : PublicationRun base p calls g auth l f i a text peer tick s tr' u) : t = u := by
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

end Discv5.PacketEncode.X86_64
