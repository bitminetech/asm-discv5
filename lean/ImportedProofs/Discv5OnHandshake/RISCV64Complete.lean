import ImportedProofs.Discv5OnHandshake.Incoming
import ImportedProofs.Discv5OnHandshake.RISCV64Select

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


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
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).miss :: probeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i (probe i).selected) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .probe) s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (frame : ScanFrame l (ramView p initial) (ramView p s))
    (prior : Pending l i (ramView p initial) (ramView p s))
    (actual : s.regs.get? .x10 = some (choice l (probe i))) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).miss :: probeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i (probe i).selected) s (Result c i) := by
  obtain ⟨path,pc,memory,kept⟩ := pos.miss
    (env.host.platform.region _ x.visit) actual
  obtain ⟨after,same⟩ := x.localStep path memory kept
  refine Block.prepend (more := probeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i (probe i).selected) (native_segment path (.same memory kept)) ?_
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
    have arg : (missState (MessageDecrypt.RISCV64.handshakeAddress linked) (choice l (probe i)) s).regs.get? .x10 =
        some (challengeSlot l j).base := by
      simp (disch := decide) only [missState,branchState,read_put_other]
      exact actual.trans (congrArg some addr)
    rw [← same] at prior matched search
    exact complete_select env after pc work state prior matched search arg

theorem handshake_complete (env : Boundary c i) :
    Done c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial (Result c i) := by
  let rest := .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).miss :: probeStep (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i (probe i).selected
  have parts := probe_plan (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial) i
  obtain ⟨s,q,start,head,frame,work,state⟩ :=
    start_segment (rest := .child .probe :: rest) env.valid env.arch env.host env.ingress.scan parts
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have before := frame.trans stable
  have data := env.ingress.scan.stable env.valid (before.stable env.valid)
  have host := env.host.scan _ _ entered.visit call
  obtain ⟨entry,t,events,path,limit,actual,back,grants,changes,saved,marks,fixed⟩ :=
    call.scan_run env.valid env.arch work data env.host.platform.unique host
  have seg := probe_segment (c := c) call work data entry path limit grants
  have y := Progress.advance (more := rest) entered seg saved fixed
  have pc := back.position
  have scan := before.scan.trans changes
  have done := complete_probe env y pc work state scan (pending env.valid scan marks) actual
  have full := Block.prepend start (Block.prepend launch (Block.prepend seg done))
  rw [parts]
  exact full

end Discv5.OnHandshake.RISCV64
