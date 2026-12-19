import ImportedProofs.Discv5OnHandshake.ARM64Authentication
import ImportedProofs.Discv5OnHandshake.ARM64Leave

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData Retained)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

variable {ops more : List (Part Access)} {port : Port} {q : Pointers}

/-- A prefix of the actual execution plan has reached this state.
    Platform grants will be needed only at reachable program points. -/
def Prefix (c : Driver l code d b initial) (i : Input) (ops : List (Part Access)) (s : State) :=
  ∃ prior trace, (plan l initial).parts i = prior ++ ops ∧ Chain (Step c i) prior initial trace s

def Visited (c : Driver l code d b initial) (i : Input) (s : State) :=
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

structure Progress (c : Driver l code d b initial) (i : Input) (ops : List (Part Access)) (s : State) : Prop where
  reached : Prefix c i ops s
  saves : SameBytes (pushed initial 6).mem s.mem (OnMessagePacket.saves l)
  fixed : fixedRegs s = fixedRegs initial

theorem Progress.visit (x : Progress c i ops s) : Visited c i s := ⟨_,x.reached⟩

theorem Progress.advance (x : Progress c i (ops ++ more) s) (block : Segment c i ops s t)
    (saved : SameBytes s.mem t.mem (OnMessagePacket.saves l))
    (fixed : fixedRegs t = fixedRegs s) : Progress c i more t :=
  ⟨x.reached.advance block,x.saves.trans saved,fixed.trans x.fixed⟩

theorem Progress.localStep {ys} (x : Progress c i (.native ys :: more) s)
    (path : Replay initial.pc (continuation initial) s ys t)
    (memory : t.mem = s.mem) (fixed : fixedRegs t = fixedRegs s) :
    Progress c i more t ∧ t.mem = s.mem := by
  have same : t.mem = s.mem := by
    exact memory
  exact ⟨⟨Prefix.advance (ops := [.native ys]) x.reached (native_segment path),
    same.symm ▸ x.saves,fixed.trans x.fixed⟩,same⟩

structure Awaiting (c : Driver l code d b initial) (i : Input)
    (ops : List (Part Access)) (q : Pointers) (port : Port) (s : State) : Prop where
  progress : Progress c i (.native ((plan l initial).call port) :: ops) s
  pc : Cursor initial (entrySite port) s
  sp : s.sp = resumeSP l
  args : Before q s port

structure Platform (c : Driver l code d b initial) (i : Input) : Prop where
  origin : initial.sp = l.sp
  entry : SaveEntry initial
  work : initial.readReg64 .x0 = l.scratch.base
  image : ∀ s, Visited c i s → ImageLoaded initial.pc s.mem
  exit : ∀ s, Visited c i s → s.pc = sitePC initial.pc 99 → ExitHost initial s

theorem call_fixed {base : Address} (port : Port) :
    fixedRegs (callState base s port) = fixedRegs s := by cases port <;> rfl

theorem Awaiting.invoke (x : Awaiting c i ops q port s)
    (v : l.Valid d) (arch : l.isa = .arm64) (host : Platform c i) :
    ∃ t, Segment c i [.native ((plan l initial).call port)] s t ∧
      Progress c i ops t ∧ AtChild initial.pc l q port t ∧ Intact l s.mem t.mem := by
  obtain ⟨path,start,data,save⟩ :=
    call_handshake v arch host.entry x.pc x.sp x.args
  have seg := native_segment (c := c) (i := i) path
  exact ⟨_,seg,Progress.advance x.progress seg save (call_fixed port),start,data⟩

end Discv5.OnHandshake.ARM64
