import ImportedProofs.Discv5NodesSend.Lease
import ImportedProofs.Discv5NodesSend.X86_64Writer

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {rec : Record}

def recordAuthority (a : MsgFinish.X86_64.Authority) : Discv5.Requirements.ResultRecord.X86_64.Authority :=
  ⟨a.readable,a.executable⟩

structure RecordMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) : Prop where
  loaded : Discv5.Model.ResultRecord.X86_64.ImageLoaded s.rip s.mem
  codeValid : (Discv5.Requirements.ResultRecord.X86_64.codeExtent s).Valid
  codeExecutable : Discv5.Requirements.ResultRecord.X86_64.Executable (recordAuthority auth) (Discv5.Requirements.ResultRecord.X86_64.codeExtent s)
  stackRead : Discv5.Requirements.ResultRecord.X86_64.Readable (recordAuthority auth) (Discv5.Requirements.ResultRecord.X86_64.stackExtent s)
  returnCanonical : canonical (Discv5.Model.ResultRecord.X86_64.link s) = true
  returnExecutable : (recordAuthority auth).exec (Discv5.Model.ResultRecord.X86_64.link s)
  returnOutside : ∀ i : Fin 9, Discv5.Model.ResultRecord.X86_64.link s ≠ Discv5.Model.ResultRecord.X86_64.sitePC s.rip i
  localRead : Discv5.Model.ResultRecord.X86_64.selected s = 0#64 → Discv5.Requirements.ResultRecord.X86_64.Readable (recordAuthority auth) (Discv5.Requirements.ResultRecord.X86_64.contextExtent s) ∧ Discv5.Requirements.ResultRecord.X86_64.Readable (recordAuthority auth) (Discv5.Requirements.ResultRecord.X86_64.stateExtent s)
  slotRead : Discv5.Model.ResultRecord.X86_64.selected s ≠ 0#64 → Discv5.Requirements.ResultRecord.X86_64.Readable (recordAuthority auth) (Discv5.Requirements.ResultRecord.X86_64.slotExtent s)

structure RecordArgs (l : Layout) (rec : Record) (s : Cpu) : Prop extends AtChild l s where
  work : Discv5.Model.ResultRecord.X86_64.scratch s = l.scratch.base
  selector : Discv5.Model.ResultRecord.X86_64.selected s = rec.selector
  lease : Lease l (byteView s.mem) rec

namespace RecordArgs
variable (h : RecordArgs l rec s)
include h

theorem state : Discv5.Model.ResultRecord.X86_64.stateBase s = l.state := by
  rw [Discv5.Model.ResultRecord.X86_64.stateBase,h.work,byteView_read64]
  exact h.lease.state

theorem pair : Discv5.Model.ResultRecord.X86_64.outcome s = (rec.ptr l,rec.size) := by
  rw [Discv5.Model.ResultRecord.X86_64.outcome,h.work,h.selector]
  have same : s.mem.readSize .q = (byteView s.mem).read64 := by
    funext a
    exact byteView_read64 _ _
  rw [same]
  exact h.lease.pair

theorem enter (g : Space l i r code) (m : RecordMapping auth s) :
    Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) s := by
  refine ⟨m.loaded,m.codeValid,m.codeExecutable,h.live,h.align g,h.direction,h.slot g,m.stackRead,
    m.returnCanonical,m.returnExecutable,m.returnOutside,?_,?_,m.localRead,m.slotRead,?_,?_⟩
  · intro _
    rw [Discv5.Requirements.ResultRecord.X86_64.contextExtent,Discv5.Requirements.ResultRecord.X86_64.stateExtent,h.work,h.state]
    exact Lease.localValid g.inner.valid
  · intro nz
    rw [Discv5.Requirements.ResultRecord.X86_64.slotExtent,h.selector]
    exact (h.lease.slot (h.selector ▸ nz)).1
  · intro z
    rw [h.state,byteView_read64]
    exact h.lease.localLength (h.selector ▸ z)
  · intro nz
    rw [h.selector,byteView_read64]
    exact h.lease.slotLength (h.selector ▸ nz)

theorem returned {xs} (entry : Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) s)
    (run : Discv5.Requirements.ResultRecord.X86_64.Completed s t xs) :
    t.regs.rax = rec.ptr l ∧ t.regs.rdx = rec.size := by
  have eq := links.record.reference (recordAuthority auth) s t xs entry run
  rw [h.pair] at eq
  exact Prod.mk.inj eq

end RecordArgs
end Discv5.NodesSend.X86_64
