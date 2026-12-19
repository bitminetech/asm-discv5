import ImportedProofs.Discv5OnHandshake.X86_64Refresh

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

def sourceFlag : Source → Word
  | .cached _ => 0
  | .supplied _ => 1

theorem complete_route (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).route :: (plan l initial).deliver src) s)
    (pos : Positioned initial l q 82 s)
    (work : q.work = l.scratch.base)
    (flag : q.flag = sourceFlag src)
    (accepted : Committed l d i j src k (byteView s.mem))
    (effect : Prepared l i j k (byteView initial.mem) (byteView s.mem)) :
    Done c i (.native (plan l initial).route :: (plan l initial).deliver src) s (Result c i) := by
  obtain ⟨path,afterBranch,memory⟩ :=
    pos.cached env.host.platform.entry pos.ctx.flag (env.host.platform.valid _)
  obtain ⟨next,same⟩ := x.localStep path memory rfl
  have ready := same.symm ▸ accepted
  have updated := same.symm ▸ effect
  refine Block.prepend (more := (plan l initial).deliver src) (native_segment path) ?_
  have targetEq := (route_branch q.flag).trans (congrArg (fun v : Word => if v = 0 then 88 else 84) flag)
  rw [targetEq] at afterBranch
  cases src with
  | cached n =>
    exact complete_dispatch env (q := q) (j := j) (src := .cached n) (k := k)
      ⟨next,afterBranch.cursor,afterBranch.sp,afterBranch.ctx⟩ work ready.decision ready.delivery updated
  | supplied row =>
    exact complete_add env (q := q) (j := j) (row := row) (k := k)
      ⟨next,afterBranch.cursor,afterBranch.sp,afterBranch.ctx⟩ work ready updated

end Discv5.OnHandshake.X86_64
