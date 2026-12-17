import ImportedProofs.Discv5OnFindNode.X86_64Identity

namespace Discv5.LogDistance.X86_64
open X86 Discv5.Baseline

structure FindMapping (authority : Authority) (s : Cpu) (imageCode : Address → Prop) : Prop where
  text : ∀ q, (code s).Contains q → imageCode q
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  loopTarget : canonical (s.rip + 7#64) = true
  hitTarget : canonical (s.rip + 40#64) = true
  returnTarget : canonical (continuation s) = true
  executable : ∀ addr, (code s).Contains addr → authority.executable addr
  leftReadable : ∀ addr, (leftBuffer s).Contains addr → authority.readable addr
  rightReadable : ∀ addr, (rightBuffer s).Contains addr → authority.readable addr
  stackReadable : ∀ addr, (stackSlot s).Contains addr → authority.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : authority.executable (continuation s)

end Discv5.LogDistance.X86_64

namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {auth : MsgFinish.X86_64.Authority}

def logAuthority (auth : MsgFinish.X86_64.Authority) : LogDistance.X86_64.Authority :=
  ⟨auth.readable,auth.executable⟩

structure LogArgs (l : Layout) (i : Input) (j : Nat) (s : Cpu) : Prop extends AtChild l s where
  left : s.regs.rdi = l.state + 72#64
  right : s.regs.rsi = memberAt l j
  fit : j < 442
  activeSlot : active i j
  nodes : Routing l i (byteView s.mem)

namespace LogArgs
variable (h : LogArgs l i j s)
include h

theorem enter (o : Start l i d code initial)
    (m : LogDistance.X86_64.FindMapping (logAuthority auth) s code) :
    LogDistance.X86_64.Entry (logAuthority auth) s := by
  have v := o.before.valid
  refine ⟨h.live,m.loaded,m.codeExtent,?_,?_,?_,?_,h.direction,m.returnStackCanonical,
    m.loopTarget,m.hitTarget,m.returnTarget,m.executable,m.leftReadable,m.rightReadable,
    m.stackReadable,m.returnOutside,m.returnExecutable⟩
  · rw [LogDistance.X86_64.leftBuffer,h.left]; exact local_valid v
  · rw [LogDistance.X86_64.rightBuffer,h.right]; exact peer_valid v h.fit
  · rw [LogDistance.X86_64.stackSlot,h.sp]; exact (o.envelope.link_inside o.arch).1
  · rw [h.sp]; exact o.envelope.x86_align v o.arch

theorem returned {xs} (checked : Equal LogDistance.X86_64.requirements)
    (entry : LogDistance.X86_64.Entry (logAuthority auth) s) (run : LogDistance.X86_64.Completed s t xs) :
    t.regs.rax = BitVec.ofNat 64 (distance i j) := by
  have result := checked.reference (logAuthority auth) s t xs entry run
  rw [h.left,h.right,identity_value h.nodes.localId,
    identity_value (h.nodes.peerId j h.fit h.activeSlot)] at result
  exact result

end LogArgs
end Discv5.OnFindNode.X86_64
