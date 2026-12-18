import Requirements.Discv5ShellOpenRISCV64Linux

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Owns)

variable {place otherPlace : Placement} {ep : UDPEndpoint} {owner : Nat} {r : ResourceState} {c : Exchange}
  {s t u z : Machine} {trace other : List Observation} {effects actual : List Receipt}

theorem certified (a : Admissible place ep owner r c s) (done : Finished place c s t trace effects) :
    Guide (layout ep s) c.replies (pc s) trace effects (link s) ∧
    effects = nativeTrace generic (scratch s) ep c ∧ Preserved place s t ∧ Storage place s t trace ∧
    inspect place s t = resultView ep (reference .linux ep c.replies).output ∧
    ∀ p b, Peer place s p → Finished place c (patch s p b) (patch t p b) trace effects := by
  obtain ⟨entry, env, bytes, rf, known⟩ := a
  obtain ⟨last, run, restored, stack, status, out, tail, receipts, _⟩ := execute entry known env bytes
  have canonical : Finished place c s last.machine last.trace last.effects := ⟨run.replay, run.address⟩
  obtain ⟨rfl, rfl, rfl⟩ := canonical.unique done
  refine ⟨run.guide, receipts, ⟨run.address, ?_, ?_, ?_, run.frame⟩,
    ⟨run.replay.traceSafe entry, tail, run.frame.memory⟩, out, fun p b peer => ⟨run.peers p b peer, run.address⟩⟩
  · rw [run.regs .a0, status]
  · rw [run.regs .stack, stack]
  · intro i
    rw [run.regs, restored, known]

theorem native (a : Admissible place ep owner r c s) (done : Finished place c s t trace effects) :
    Native ep owner r c s effects := by
  obtain ⟨corr, safe⟩ := nativeProof generic (scratch s) a.2.1
  obtain ⟨final, _, published⟩ := safe.issued
  obtain ⟨slot, owns, token⟩ := published.posix (owner := owner) rfl
  rw [(certified a done).2.1]
  refine ⟨rfl, corr, safe, ⟨final, published, slot, owns, token, published.basic⟩, ?_, (bounded ep c.replies).2⟩
  simpa only [nativeTrace, List.length_map] using (bounded ep c.replies).1

theorem paired (pair : Paired place otherPlace ep owner r c s u t z trace other effects actual) :
    trace = other ∧ inspect place s t = inspect otherPlace u z ∧
    GPR.a0.read t = GPR.a0.read z ∧ effects = actual := by
  obtain ⟨a, b, same, left, right⟩ := pair
  obtain ⟨one, log, abi, _, result, _⟩ := certified a left
  obtain ⟨two, log', abi', _, result', _⟩ := certified b right
  have base : localBase s = localBase u := congrArg Layout.stack same
  have requests : effects = actual := by rw [log, log', scratch, scratch, base]
  have current : pc s = pc u := congrArg Layout.base same
  have stop : link s = link u := congrArg Layout.stop same
  rw [same] at one
  exact ⟨one.unique two current requests stop, result.trans result'.symm,
    abi.2.1.trans abi'.2.1.symm, requests⟩

theorem equal : Equal requirements where
  reference := by
    intro place ep owner r c s t trace effects a done
    obtain ⟨_, _, abi, _, out, _⟩ := certified a done
    obtain ⟨_, _, _, ⟨_, published, _⟩, _⟩ := native a done
    exact ⟨abi.2.1.trans (congrArg some published.basic.1.symm), published.basic.1, out⟩
  abi := fun _ _ _ _ _ _ _ _ _ a done => (certified a done).2.2.1
  memorySafety := fun _ _ _ _ _ _ _ _ _ a done => (certified a done).2.2.2.1
  termination := by
    intro place ep owner r c s a
    obtain ⟨entry, env, bytes, rf, known⟩ := a
    obtain ⟨t, run, _, _, _, _, _, _, bound⟩ := execute entry known env bytes
    have done : Finished place c s t.machine t.trace t.effects := ⟨run.replay, run.address⟩
    refine ⟨_, _, _, done, bound, fun _ _ _ alt => done.unique alt, ?_⟩
    intro mid pre used path
    obtain ⟨suffix, rest, steps, eff, replay⟩ := path.extend done.1 done.2
    refine ⟨?_, path.traceSafe entry, suffix, rest, steps, eff, replay⟩
    rw [steps, List.length_append] at bound
    omega
  concurrency := by
    refine ⟨?_, ?_, ?_⟩
    · intro place ep owner r c s a mid pre used run addr peer event member
      exact eventApart peer (run.traceSafe a.1 event member)
    · intro place ep owner r c s t trace effects a done
      exact (certified a done).2.2.2.2.2
    · intro place ep owner r c s other a slot token
      exact ⟨a.1, ⟨a.2.1.ready.peer slot token, a.2.1.close⟩, a.2.2⟩
  publicTrace := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).1
  disclosure := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair => (paired pair).2
  timing := by
    intro cost place otherPlace ep owner r c s u t z trace other effects actual pair
    rw [(paired pair).1]
  effects := fun _ _ _ _ _ _ _ _ _ a done => native a done


end Discv5.ShellOpen.RISCV64.Linux
