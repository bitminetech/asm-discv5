import ImportedProofs.Discv5OnHandshake.X86_64Decrypt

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


open PacketEncode.X86_64 (fixedRegs)
variable {q : Pointers} {more : List (Part Access)}

theorem copy_sender (env : Boundary c i)
    (head : Awaiting c i (.child .sender :: (.native ((plan l initial).call .recipient) :: more)) q .sender s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    ∃ m t : Cpu, Segment c i ((plan l initial).invoke .sender) s t ∧
      Awaiting c i more q .recipient t ∧
      Intact l (byteView s.mem) (byteView m.mem) ∧ Moved l .initiator (byteView m.mem) (byteView t.mem) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  obtain ⟨_,host⟩ := env.host.copy m q .initiator entered.visit call
  obtain ⟨t,events,path⟩ := party_run (side := .initiator) env.valid env.arch
    call work state host
  have block := sender_segment (c := c) (i := i) call work state path
  have fixed : fixedRegs t = fixedRegs m := by
    have keep := congrArg fixedRegs path.kept
    exact keep
  have y := Progress.advance (more := .native ((plan l initial).call .recipient) :: more)
    entered block path.frame fixed
  have back : Resume initial.rip l q .sender t :=
    ⟨path.pc,path.sp,path.live,path.ctx⟩
  have pos := back.position (env.host.platform.image t y.visit)
  refine ⟨m,t,launch.append block,⟨y,pos.cursor,pos.sp,⟨pos.ctx,?_⟩⟩,stable,path.data⟩
  rw [work]
  have cursor := path.cursor
  have offset : (Party.dst l .initiator).base + 32 = l.scratch.base + 11056 := by
    change l.scratch.base + 11024 + 32 = _
    rw [BitVec.add_assoc]
    rfl
  rw [offset] at cursor
  exact cursor

theorem copy_recipient (env : Boundary c i)
    (head : Awaiting c i (.child .recipient :: (.native ((plan l initial).call .derive) :: more)) q .recipient s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    ∃ m t : Cpu, Segment c i ((plan l initial).invoke .recipient) s t ∧
      Awaiting c i more q .derive t ∧
      Intact l (byteView s.mem) (byteView m.mem) ∧ Moved l .recipient (byteView m.mem) (byteView t.mem) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  obtain ⟨_,host⟩ := env.host.copy m q .recipient entered.visit call
  obtain ⟨t,events,path⟩ := party_run (side := .recipient) env.valid env.arch
    call work state host
  have block := recipient_segment (c := c) (i := i) call work state path
  have fixed : fixedRegs t = fixedRegs m := by
    have keep := congrArg fixedRegs path.kept
    exact keep
  have y := Progress.advance (more := .native ((plan l initial).call .derive) :: more)
    entered block path.frame fixed
  have back : Resume initial.rip l q .recipient t :=
    ⟨path.pc,path.sp,path.live,path.ctx⟩
  have pos := back.position (env.host.platform.image t y.visit)
  refine ⟨m,t,launch.append block,⟨y,pos.cursor,pos.sp,pos.ctx⟩,stable,path.data⟩

end Discv5.OnHandshake.X86_64
