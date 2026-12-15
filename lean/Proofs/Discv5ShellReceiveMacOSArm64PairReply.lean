import Proofs.Discv5ShellReceiveMacOSArm64PairDispatch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

structure PairOutput (r : PairPollResult due origin) where
  value : Address
  low : r.result.map (fun v => v.truncate 32) = some (value.truncate 32)

def reported (c : Context) (m : Memory) (socket queue : BitVec 16) :=
  (m.write16 (c.sp+206) socket).write16 (c.sp+214) queue

def pairMemory (c : Context) (m : Memory) : PairPollResult due origin → Memory
  | .error err _ => m.write32 c.process.errnoAddress err.toBitVec
  | .socket x y _ => reported c m x y
  | .elapsed .. => reported c m 0 1
  | .unreliableQueue flags .. => reported c m 0 flags
  | .pending | .canceled => m

def pairReply (c : Context) (s : State) (r : PairPollResult due origin)
    (response : PairOutput r) : ServiceReturn :=
  ⟨response.value,pairMemory c s.mem r⟩

theorem pair_model (c : Context) (s : State) (r : PairPollResult due origin) (out : PairOutput r) :
    ∃ canonical, pairPollReturn c.process s.mem (c.sp+200) r = some canonical ∧
      (pairReply c s r out).memory = canonical.memory ∧
      (pairReply c s r out).value.truncate 32 = canonical.value.truncate 32 := by
  have word := out.low
  cases r with
  | pending | canceled => cases word
  | error => exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩
  | socket | elapsed | unreliableQueue =>
    refine ⟨_,rfl,?_,(Option.some.inj word).symm⟩
    simp [pairReply,pairMemory,reported,BitVec.add_assoc,BitVec.reduceAdd]

theorem reported_flags (c : Context) (m : Memory) (x y : BitVec 16) :
    (reported c m x y).read16 (c.sp+206) = x ∧ (reported c m x y).read16 (c.sp+214) = y := by
  have pair := two_poll_words m (c.sp+200) x y
  rw [BitVec.add_assoc c.sp 200 6,BitVec.add_assoc c.sp 200 14] at pair
  exact pair

open Changes (Allows)

theorem working_first (c : Context) : Allows (working c) (atOffset c.sp 64) 144 :=
  fun i hi => .inl ⟨i,hi,rfl⟩

theorem working_second (c : Context) : Allows (working c) (atOffset c.sp 212) 4 :=
  fun i hi => .inr (.inl ⟨i,hi,rfl⟩)

theorem pair_work (c : Context) (m : Memory) (r : PairPollResult due origin) :
    Changes (working c) m (pairMemory c m r) := by
  have h := Changes.refl (working c) m
  have f := (working_first c).part 142 2 (by decide)
  have g := (working_second c).part 2 2 (by decide)
  unfold atOffset at f g
  rw [BitVec.add_assoc] at f g
  cases r with
  | error err _ => exact h.word err.toBitVec (fun i hi => .inr (.inr ⟨i,hi,rfl⟩))
  | socket x y _ => exact (h.half x f).half y g
  | elapsed => exact (h.half 0 f).half 1 g
  | unreliableQueue flags _ _ => exact (h.half 0 f).half flags g
  | pending | canceled => exact h

theorem pair_access {m : Memory} (a : Area c) (x : Access c m) (r : PairPollResult due origin) :
    Access c (pairMemory c m r) := by
  have f := a.frame.subspan 206 2 (by decide)
  have g := a.frame.subspan 214 2 (by decide)
  cases r with
  | error err _ => exact x.word err.toBitVec a.errno
  | socket p q _ => exact (x.half p f).half q g
  | elapsed => exact (x.half 0 f).half 1 g
  | unreliableQueue flags _ _ => exact (x.half 0 f).half flags g
  | pending | canceled => exact x

end Timer

end Discv5.ShellReceive.MacOS.ARM64
