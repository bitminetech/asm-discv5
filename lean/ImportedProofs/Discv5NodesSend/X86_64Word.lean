import Requirements.Discv5RLPUIntX86_64
import ImportedProofs.Discv5NodesSend.X86_64Write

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

variable {a : Id} {value : Word}

structure AtChild (l : Layout) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = level l
  live : s.ms = none
  direction : s.flags.df = false

theorem AtChild.align (h : AtChild l s) (g : Space l i r code) : s.regs.rsp.toNat % 16 = 8 := by
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,h.arch]
  have pre := g.inner.valid.stackAlign
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,width]
  omega

theorem AtChild.slot (h : AtChild l s) (g : Space l i r code) :
    (⟨s.regs.rsp,8⟩ : Region).Valid := by
  have hi := g.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp]
  change (level l).toNat + 8 ≤ 2^64
  rw [g.level_nat]
  omega

def scalarAuthority (a : MsgFinish.X86_64.Authority) : RLPUInt.X86_64.Authority :=
  ⟨a.readable,a.writable,a.executable⟩

structure ScalarArgs (l : Layout) (a : Id) (value : Word) (s : Cpu) : Prop extends AtChild l s where
  ptr : s.regs.rdi = atField l a.length
  valueEq : s.regs.rsi = value

theorem ScalarArgs.output (h : ScalarArgs l a value s) :
    RLPUInt.X86_64.output s = ⟨atField l a.length,(RLPUInt.reference value).length⟩ := by
  rw [RLPUInt.X86_64.output,RLPUInt.X86_64.result,h.ptr,h.valueEq]

structure ScalarMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (image : Address → Prop) : Prop where
  loaded : RLPUInt.X86_64.ImageLoaded s.rip s.mem
  valid : (RLPUInt.X86_64.code s).Valid
  text : ∀ q, (RLPUInt.X86_64.code s).Contains q → image q
  back : canonical (s.regs.rsp + 8#64) = true
  nonzero : canonical (s.rip + 13#64) = true
  long : canonical (s.rip + 30#64) = true
  loop : canonical (s.rip + 62#64) = true
  resume : canonical (RLPUInt.X86_64.continuation s) = true
  fetch : ∀ q, (RLPUInt.X86_64.code s).Contains q → auth.executable q
  write : ∀ q, (RLPUInt.X86_64.output s).Contains q → auth.writable q
  read : ∀ q, (RLPUInt.X86_64.returnSlot s).Contains q → auth.readable q
  outside : ¬ (RLPUInt.X86_64.code s).Contains (RLPUInt.X86_64.continuation s)
  exec : auth.executable (RLPUInt.X86_64.continuation s)

theorem scalar_entry (g : Space l i r code) (h : ScalarArgs l a value s)
    (grant : Slice l code a (RLPUInt.reference value)) (m : ScalarMapping auth s code) :
    RLPUInt.X86_64.Entry (scalarAuthority auth) s := by
  refine ⟨h.live,m.loaded,m.valid,?_,?_,h.slot g,?_,?_,h.align g,h.direction,m.back,m.nonzero,
    m.long,m.loop,m.resume,m.fetch,m.write,m.read,m.outside,m.exec⟩
  · rw [h.output]; exact grant.inside.1
  · rw [h.output]; exact grant.endOK
  · rw [h.output]; exact grant.separate m.text
  · rw [h.output,RLPUInt.X86_64.returnSlot,h.sp]
    intro q hit out
    exact grant.stack _ (.inl (return_in g h.arch hit)) out

end Discv5.NodesSend.X86_64
