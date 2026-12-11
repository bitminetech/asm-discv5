import Proofs.Discv5ShellReceiveRISCV64LinuxPublicTrap
import Proofs.Discv5ShellReceiveRISCV64LinuxRun
import Proofs.Discv5ShellReceiveRISCV64LinuxTrapPeer

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc userEnvCall user_trap)

set_option maxHeartbeats 1500000

theorem pollStep {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} {before : RunState} (entry : Entry place table socket deadline initial)
    (ready : Reached place initial before (sitePC (pc initial) 35))
    (loan : pollLoan place initial (pollCall place before.machine))
    (number : (pollCall place before.machine).number = 73) (reply : PollCompletion) :
    ∃ after, Reached place initial after (sitePC (pc initial) 36) ∧
      after.registers = update before.registers .a0 (rawPoll reply) ∧
      after.machine.mem = pollMemory place before.machine reply ∧
      after.trace = before.trace ++ [.poll (pc before.machine) (granulesAt (pc before.machine) (siteAt 35).encoding)
        (pollCall place before.machine)] ∧
      after.effects = before.effects ++ [.poll (pollCall place before.machine) reply] := by
  let resume := pc before.machine + 4
  have resumePC : resume = sitePC (pc initial) 36 := by
    unfold resume
    simp only [pc, ready.address, Option.getD_some]
    change (pc initial + 94#64) + 4#64 = pc initial + 98#64
    rw [BitVec.add_assoc]
    rfl
  let target := complete (put before.machine .nextPC resume) resume (rawPoll reply)
    (pollMemory place before.machine reply)
  let after : RunState :=
    ⟨target, update before.registers .a0 (rawPoll reply),
      before.trace ++ [.poll (pc before.machine) (granulesAt (pc before.machine) (siteAt 35).encoding)
        (pollCall place before.machine)], before.effects ++ [.poll (pollCall place before.machine) reply]⟩
  have stable := ready.frame.runtime entry
  have actual := currentAt_of_entry entry ⟨stable, ready.frame.memory⟩ (slotListed 35) ready.address
  have atTrap := trapPrepare (stable.1.trans entry.user) ready.address
  have stepped : Replay place initial before.machine
      [.poll (pc before.machine) (granulesAt (pc before.machine) (siteAt 35).encoding) (pollCall place before.machine)]
      [.poll (pollCall place before.machine) reply] target :=
    .poll (siteAt 35) actual rfl rfl loan number atTrap reply (.done _)
  have mirrored : PeerPath place initial stepped :=
    .poll (i := siteAt 35) (actual := actual) (site := rfl) (isTrap := rfl)
      (grant := loan) (number := number) (trap := atTrap)
      (fun _ _ peer => patchPoll entry ready.frame ready.address loan number reply peer)
      (pollPublic entry ready.frame ready.address loan number reply) (.done _)
  refine ⟨after, ⟨resumePC ▸ read_put _ _ _, completeRegisters ready.regs _ _ _, ?_,
    ready.replay.append stepped, ready.peers.append mirrored⟩, rfl, rfl, rfl, rfl⟩
  exact ready.frame.trans (completeKept (pollOutside _ _ _) (fun _ => PollWrites.allowed loan) _ _)

theorem receiveStep {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} {before : RunState} (entry : Entry place table socket deadline initial)
    (ready : Reached place initial before (sitePC (pc initial) 57))
    (loan : receiveLoan place initial (receiveCall place before.machine))
    (number : (receiveCall place before.machine).number = 207)
    (flags : (receiveCall place before.machine).flags = 64) (reply : ReceiveCompletion) :
    ∃ after, Reached place initial after (sitePC (pc initial) 58) ∧
      after.registers = update before.registers .a0 (rawReceive reply) ∧
      after.machine.mem = receiveMemory place before.machine reply ∧
      after.trace = before.trace ++ [.receive (pc before.machine) (granulesAt (pc before.machine) (siteAt 57).encoding)
        (receiveCall place before.machine)] ∧
      after.effects = before.effects ++ [.receive (receiveCall place before.machine) reply] := by
  let resume := pc before.machine + 4
  have resumePC : resume = sitePC (pc initial) 58 := by
    unfold resume
    simp only [pc, ready.address, Option.getD_some]
    change (pc initial + 160#64) + 4#64 = pc initial + 164#64
    rw [BitVec.add_assoc]
    rfl
  let target := complete (put before.machine .nextPC resume) resume (rawReceive reply)
    (receiveMemory place before.machine reply)
  let after : RunState :=
    ⟨target, update before.registers .a0 (rawReceive reply),
      before.trace ++ [.receive (pc before.machine) (granulesAt (pc before.machine) (siteAt 57).encoding)
        (receiveCall place before.machine)], before.effects ++ [.receive (receiveCall place before.machine) reply]⟩
  have stable := ready.frame.runtime entry
  have actual := currentAt_of_entry entry ⟨stable, ready.frame.memory⟩ (slotListed 57) ready.address
  have atTrap := trapPrepare (stable.1.trans entry.user) ready.address
  have stepped : Replay place initial before.machine
      [.receive (pc before.machine) (granulesAt (pc before.machine) (siteAt 57).encoding) (receiveCall place before.machine)]
      [.receive (receiveCall place before.machine) reply] target :=
    .receive (siteAt 57) actual rfl rfl loan number flags atTrap reply (.done _)
  have mirrored : PeerPath place initial stepped :=
    .receive (i := siteAt 57) (actual := actual) (site := rfl) (isTrap := rfl)
      (grant := loan) (number := number) (flags := flags) (trap := atTrap)
      (fun _ _ peer => patchReceive entry ready.frame ready.address loan number flags reply peer)
      (receivePublic entry ready.frame ready.address loan number flags reply) (.done _)
  refine ⟨after, ⟨resumePC ▸ read_put _ _ _, completeRegisters ready.regs _ _ _, ?_,
    ready.replay.append stepped, ready.peers.append mirrored⟩, rfl, rfl, rfl, rfl⟩
  exact ready.frame.trans (completeKept (receiveOutside _ _ _) (fun _ => ReceiveWrites.allowed loan) _ _)

end Discv5.ShellReceive.RISCV64.Linux
