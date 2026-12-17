import ImportedProofs.Discv5RequestsResend.X86_64Invoke
namespace Discv5.RequestsResend.X86_64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

structure Selected (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (j : Fin 32) (m n : Arm64.Memory) : Prop where
  chosen : active l m a j.val = true
  round : Round l code a m n i j.val

theorem Selected.source {beforeMem : Arm64.Memory} (o : Start l i a code initial)
    (r : Selected l i a code j (byteView initial.mem) beforeMem) :
    Space (selectSlot l j) (feed l (byteView initial.mem) a i j.val) code ∧ Buffer (selectSlot l j) (feed l (byteView initial.mem) a i j.val) j (wireAt (byteView initial.mem) l j.val) beforeMem := by
  exact ⟨r.round.scan.space.selected j,r.round.scan.buffer o.counts r.chosen⟩

def Inv (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .inspect pos, s =>
      Searching l a code initial pos (sitePC initial.rip (loopSite pos)) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i pos
  | .test j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 14) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i j.val
  | .node j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 16) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i j.val
  | .nodeResult j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 20) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i j.val ∧
      s.regs.rax = (pair (byteView initial.mem) l j a 0)
  | .endpoint j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 22) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i j.val
  | .endpointResult j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 26) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i j.val ∧
      s.regs.rax = (pair (byteView initial.mem) l j a 72)
  | .ready j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 28) s ∧
      Selected l i a code j (byteView initial.mem) (byteView s.mem)
  | .formatted j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 31) s ∧
      Payload (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) (byteView s.mem) ∧
      ∃ r, Selected l i a code j (byteView initial.mem) r ∧
        Reply.Stable (selectSlot l j) r (byteView s.mem) ∧ Preserved (selectSlot l j) code r (byteView s.mem)
  | .sent j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 35) s ∧ s.regs.rax = l.nonce.base ∧
      ∃ r, Selected l i a code j (byteView initial.mem) r ∧
        Sent (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) code r (byteView s.mem)
  | .stored j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 39) s ∧
      ∃ r u, Selected l i a code j (byteView initial.mem) r ∧
        Deposited (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) j code r u (byteView s.mem)
  | .next j, s =>
      Pinned l a code initial j.val (sitePC initial.rip 42) s ∧
      Round l code a (byteView initial.mem) (byteView s.mem) i (j.val+1)
  | .done, s => ResultState l i a code initial s


end Discv5.RequestsResend.X86_64
