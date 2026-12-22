import ImportedProofs.Secp256k1Sign.WhoSavedRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (NativeEffects projectedCPU projectedMemory projected_permissions_rwx
    projected_read projected_reg)
open Discv5.Random.RISCV64 (ExactRun Boundary ticks run_wrapper_fixed)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)
open Discv5.PacketEncode.RISCV64 (translation)

open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack outputArea)
open Discv5.PacketEncode (SameBytes)

variable {j : Nat} {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
    {y v w : RegisterMachine}
attribute [local irreducible] keyContext publicKey ephemeral

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {b : DrawSpace} {m' n' z' y' v' w' : RegisterMachine}

open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI finish_frame)

variable {ev : KeyTrace} {out : CPU × RegisterMachine} {last final : RegisterMachine}

def failedState (s t : CPU) := {t with pc := s.pc + 510}

def badEvents (r : Runtime layout ordinary) (ev : KeyTrace) (t : CPU) :=
  ev.localEvents ++ [wrapperObservations (failedState r.initial t) (block r.link .exit)]

structure Invalid (r : Runtime layout ordinary) (i : Input) (out : CPU × RegisterMachine)
    (last final : RegisterMachine) : Prop where
  branch : route i = .badKey
  correct : ∀ code, Correct i code (exitState (failedState r.initial out.1)).mem
  abi : WrapperReturnABI r.initial (exitState (failedState r.initial out.1))
  path : r.localRun 38 last (failedState r.initial out.1) .exit final
  done : Running r final (exitState (failedState r.initial out.1))

theorem KeyRun.invalid (h : KeyRun r p a link i j ev out last)
    (o : AnswerEntry r p a link i j) (bad : publicKey (ephemeral i) = none) :
    ∃ final, Invalid r i out last final := by
  have endState : afterKeyTest r i out.1 = failedState r.initial out.1 := by
    rw [afterKeyTest,bad];rfl
  have checked := h.result.1
  have saved := h.saved
  have running := checked.running
  rw [endState] at saved running
  have top : (failedState r.initial out.1).reg 2 = frameSP r.initial := checked.active.stack
  obtain ⟨abi,mem⟩ := finish_frame saved top o.opening.even
  obtain ⟨final,run,done⟩ := running.finish 38 rfl top o.opening.restore
  obtain ⟨route,ref⟩ := route_key o.wait bad
  refine ⟨final,route,?_,abi,run,done⟩
  intro code
  rw [mem]
  have valid : i.layout.Valid i.send := by
    cases h with
    | done ready _ _ _ => exact ready.draw.start.valid
  exact checked.selected.1.correct (j := ⟨j,waiting_bound o.wait⟩) valid o.wait checked.actions ref

theorem KeyRun.bad_same {out' last'}
    (x : KeyRun r p a link i j ev out last) (y : KeyRun d q b link k j ev out' last')
    (same : Common r d) : badEvents r ev out.1 = badEvents d ev out'.1 := by
  have pc : (failedState r.initial out.1).pc = (failedState d.initial out'.1).pc :=
    congrArg (· + 510) same.pc
  have sp : (failedState r.initial out.1).reg 2 = (failedState d.initial out'.1).reg 2 :=
    x.result.1.active.stack.trans ((show frameSP r.initial = frameSP d.initial from
      by rw [frameSP,frameSP,same.stack]).trans y.result.1.active.stack.symm)
  have exit := Segment.public .exit d.link pc sp
  simp only [Segment.part] at exit
  rw [badEvents,badEvents,same.link,exit]

end Discv5.OnWhoareyou.RISCV64
