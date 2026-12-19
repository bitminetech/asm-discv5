import ImportedProofs.Discv5OnHandshake.X86_64RecordReports
import ImportedProofs.Discv5OnHandshake.X86_64Leave

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData Retained)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {ops more : List (Part Access)} {port : Port} {q : Pointers}

/-- A prefix of the actual execution plan has reached this state.
    Platform grants will be needed only at reachable program points. -/
def Prefix (c : Driver auth l code d b initial) (i : Input) (ops : List (Part Access)) (s : Cpu) :=
  ∃ prior trace, (plan l initial).parts i = prior ++ ops ∧ Chain (Step c i) prior initial trace s

def Visited (c : Driver auth l code d b initial) (i : Input) (s : Cpu) :=
  ∃ ops, Prefix c i ops s

theorem Prefix.next {events} (here : Prefix c i (ops ++ more) s)
    (path : Chain (Step c i) ops s events t) : Prefix c i more t := by
  obtain ⟨before,_,eq,prior⟩ := here
  exact ⟨before ++ ops,_,by rw [List.append_assoc,eq],prior.append path⟩

theorem Prefix.advance (here : Prefix c i (ops ++ more) s)
    (block : Segment c i ops s t) : Prefix c i more t := by
  obtain ⟨_,v,path⟩ := block.1
  have eq := (block.2 _ _ path).2
  subst v
  exact here.next path

structure Progress (c : Driver auth l code d b initial) (i : Input) (ops : List (Part Access)) (s : Cpu) : Prop where
  reached : Prefix c i ops s
  saves : SameBytes (byteView (frameState initial).mem) (byteView s.mem) (OnMessagePacket.saves l)
  fixed : fixedRegs s = fixedRegs initial

theorem Progress.visit (x : Progress c i ops s) : Visited c i s := ⟨_,x.reached⟩

theorem Progress.advance (x : Progress c i (ops ++ more) s) (block : Segment c i ops s t)
    (saved : SameBytes (byteView s.mem) (byteView t.mem) (OnMessagePacket.saves l))
    (fixed : fixedRegs t = fixedRegs s) : Progress c i more t :=
  ⟨x.reached.advance block,x.saves.trans saved,fixed.trans x.fixed⟩

theorem Progress.localStep {ys} (x : Progress c i (.native ys :: more) s)
    (path : Replay initial.rip (continuation initial) s ys t)
    (memory : t.mem = s.mem) (fixed : fixedRegs t = fixedRegs s) :
    Progress c i more t ∧ (byteView t.mem) = (byteView s.mem) := by
  have same : (byteView t.mem) = (byteView s.mem) := by
    rw [memory]
  exact ⟨⟨Prefix.advance (ops := [.native ys]) x.reached (native_segment path),
    same.symm ▸ x.saves,fixed.trans x.fixed⟩,same⟩

structure Awaiting (c : Driver auth l code d b initial) (i : Input)
    (ops : List (Part Access)) (q : Pointers) (port : Port) (s : Cpu) : Prop where
  progress : Progress c i (.native ((plan l initial).call port) :: ops) s
  pc : Cursor initial (entrySite port) s
  sp : s.regs.rsp = resumeSP l
  args : Before q s port

structure Platform (c : Driver auth l code d b initial) (i : Input) : Prop where
  origin : initial.regs.rsp = l.sp
  entry : SaveEntry initial
  work : initial.regs.rdi = l.scratch.base
  image : ∀ s, Visited c i s → ImageLoaded initial.rip s.mem
  forward : initial.flags.df = false
  target : ∀ port, canonical (childPC initial.rip (targetChild port)) = true
  valid : ∀ j, canonical (sitePC initial.rip j) = true
  exit : ExitHost initial

theorem launch_fixed {base : Address} (port : Port) : fixedRegs (launch base port s) = fixedRegs s := rfl

private theorem move_fixed (dst : GPR) (val pc : Address) :
    fixedRegs (movePC s dst val pc) = fixedRegs s := rfl

private theorem zero_fixed (dst : GPR) (pc : Address) :
    fixedRegs (ChallengeFind.X86_64.zeroRegister s dst pc) = fixedRegs s := rfl

theorem call_fixed {base : Address} (port : Port) :
    fixedRegs (callState base s port) = fixedRegs s := by
  unfold callState
  rw [launch_fixed]
  cases port <;> simp only [prepare,probeArgsState,decodeArgsState,equalArgsState,nodeArgsState,
    verifyArgsState,senderArgsState,recipientArgsState,deriveArgsState,openArgsState,putArgsState,
    addArgsState,dispatchArgsState,move_fixed,zero_fixed]

theorem platform_forward (fixed : fixedRegs t = fixedRegs s) : t.flags.df = s.flags.df :=
  congrArg (fun x => x.2.2.2.2.2) fixed

theorem Awaiting.invoke (x : Awaiting c i ops q port s)
    (v : l.Valid d) (arch : l.isa = .x86_64) (host : Platform c i) :
    ∃ t, Segment c i [.native ((plan l initial).call port)] s t ∧
      Progress c i ops t ∧ AtChild initial.rip l q port t ∧ Intact l (byteView s.mem) (byteView t.mem) := by
  obtain ⟨path,start,data,save⟩ :=
    call_handshake v arch host.entry x.pc x.sp x.args
      ((platform_forward x.progress.fixed).trans host.forward) (host.target _)
  have seg := native_segment (c := c) (i := i) path
  exact ⟨_,seg,Progress.advance x.progress seg save (call_fixed port),start,data⟩

end Discv5.OnHandshake.X86_64
