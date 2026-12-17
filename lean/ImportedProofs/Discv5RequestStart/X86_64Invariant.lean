import ImportedProofs.Discv5RequestStart.X86_64Invoke
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (j : Fin 32) (m b n : Arm64.Memory) : Prop where
  chosen : vacant l m = some j.val
  installed : Installed l code j a i b n

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start l i a code initial)
    (r : Selected l i a code j (byteView initial.mem) (byteView (boot initial l).mem) beforeMem) :
    Space (selectSlot l j) i code ∧ Buffer (selectSlot l j) i j (message l a (byteView initial.mem)) beforeMem := by
  have before := o.origin
  have data := r.installed.buffer o.space o.data.ok before.data before.peer
  rw [before.wire] at data
  exact ⟨o.space.selected j,data⟩

def Inv (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching l a code initial pos (sitePC initial.rip (loopSite pos)) s ∧
      (byteView s.mem) = (byteView (boot initial l).mem)
  | .busy j, s =>
      Searching l a code initial j.val (sitePC initial.rip 17) s ∧
      (byteView s.mem) = (byteView (boot initial l).mem)
  | .free j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 22) s ∧
      vacant l (byteView initial.mem) = some j.val ∧
      (byteView s.mem) = (byteView (boot initial l).mem)
  | .clear j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 25) s ∧
      vacant l (byteView initial.mem) = some j.val ∧
      Cleared l code j (byteView (boot initial l).mem) (byteView s.mem)
  | .copied j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 29) s ∧
      vacant l (byteView initial.mem) = some j.val ∧
      Prepared l code j a.node (byteView (boot initial l).mem) (byteView s.mem)
  | .ready j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 49) s ∧
      Selected l i a code j (byteView initial.mem) (byteView (boot initial l).mem) (byteView s.mem)
  | .formatted j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 52) s ∧
      Payload (selectSlot l j) (packet l a i (byteView initial.mem)) (byteView s.mem) ∧
      ∃ r, Selected l i a code j (byteView initial.mem) (byteView (boot initial l).mem) r ∧
        Reply.Stable (selectSlot l j) r (byteView s.mem) ∧ Preserved (selectSlot l j) code r (byteView s.mem)
  | .sent j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 56) s ∧ s.regs.rax = l.nonce.base ∧
      ∃ r, Selected l i a code j (byteView initial.mem) (byteView (boot initial l).mem) r ∧
        Sent (selectSlot l j) (packet l a i (byteView initial.mem)) code r (byteView s.mem)
  | .stored j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 60) s ∧
      ∃ r u, Selected l i a code j (byteView initial.mem) (byteView (boot initial l).mem) r ∧
        Deposited (selectSlot l j) (packet l a i (byteView initial.mem)) j code r u (byteView s.mem)
  | .done, s => ResultState l i a code initial s


end Discv5.RequestStart.X86_64
