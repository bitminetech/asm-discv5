import ImportedProofs.Discv5OnHandshake.Incoming
import ImportedProofs.Discv5OnHandshake.ARM64Select

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


open OnMessagePacket (choice ScanFrame)

def probeStep (p : Plan Access) (i : Input) : Option Nat → List (Part Access)
  | none => p.exit
  | some j => p.select i j

theorem probe_plan (p : Plan Access) (i : Input) :
    p.parts i = .native p.enter :: (p.invoke .probe ++
      (.native p.miss :: probeStep p i (probe i).selected)) := by
  unfold Plan.parts
  cases (probe i).selected <;> rfl

theorem complete_probe {q : Pointers} (env : Boundary c i)
    (x : Progress c i (.native (plan l initial).miss :: probeStep (plan l initial) i (probe i).selected) s)
    (pos : Positioned initial l q (resumeSite .probe) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (frame : ScanFrame l initial.mem s.mem)
    (prior : Pending l i initial.mem s.mem)
    (actual : s.readReg64 (.gpr 0) = choice l (probe i)) :
    Done c i (.native (plan l initial).miss :: probeStep (plan l initial) i (probe i).selected) s (Result c i) := by
  obtain ⟨path,pc,memory⟩ := pos.miss
    env.host.platform.entry actual
  obtain ⟨after,same⟩ := x.localStep path memory rfl
  refine Block.prepend (more := probeStep (plan l initial) i (probe i).selected) (native_segment path) ?_
  rw [challenge_branch env.valid] at pc
  by_cases miss : choice l (probe i) = 0
  · have failed := probe_miss env.valid miss
    have none := (challenge_zero env.valid).mp miss
    rw [none] at after ⊢
    rw [if_pos none] at pc
    refine reject env after pc (same.symm ▸ prior) ?_
    intro j src k clear
    rw [failed]
    exact nofun
  · obtain ⟨j,addr,_,matched,search⟩ :=
      env.ingress.hit env.valid (Classical.choice env.decoded) env.reply frame miss
    rw [matched.found] at after ⊢
    rw [if_neg (mt (challenge_zero env.valid).mpr miss)] at pc
    have arg : (missState initial.pc (choice l (probe i)) s).readReg64 (.gpr 0) =
        (challengeSlot l j).base := by
      exact actual.trans addr
    rw [← same] at prior matched search
    exact complete_select env after pc work state prior matched search arg

theorem handshake_complete (env : Boundary c i) :
    Done c i ((plan l initial).parts i) initial (Result c i) := by
  let rest := .native (plan l initial).miss :: probeStep (plan l initial) i (probe i).selected
  have parts := probe_plan (plan l initial) i
  obtain ⟨s,q,start,head,frame,work,state⟩ :=
    start_segment (rest := .child .probe :: rest) env.valid env.arch env.host env.ingress.scan parts
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have before := frame.trans stable
  have data := env.ingress.scan.stable env.valid (before.stable env.valid)
  have host := env.host.scan _ _ entered.visit call
  obtain ⟨entry,t,events,path,limit,actual,back,grants,changes,saved,marks,fixed⟩ :=
    call.scan_run env.valid env.arch work data host
  have seg := probe_segment (c := c) call work data entry path limit grants
  have y := Progress.advance (more := rest) entered seg saved fixed
  have pc := back.position (env.host.platform.image _ y.visit)
  have scan := before.scan.trans changes
  have done := complete_probe env y pc work state scan (pending env.valid scan marks) actual
  have full := Block.prepend start (Block.prepend launch (Block.prepend seg done))
  rw [parts]
  exact full

end Discv5.OnHandshake.ARM64
