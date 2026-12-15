import Proofs.Discv5ShellReceiveMacOSArm64DatagramExit

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest senderCapacity packetCapacity eventCapacity)
open Discv5.Bucket.ARM64 (write64_outside read64_write64_disjoint read64_write64)

theorem partial_outside {p a : Address} {n : Nat} (m : Memory) (bytes : List (Fin n × UInt8))
    (free : Apart p a n) : (partialWrite m a bytes).cells p = m.cells p := by
  induction bytes generalizing m with
  | nil => rfl
  | cons b bs ih =>
    refine (ih (m.write8 (a + BitVec.ofNat 64 b.1.val) b.2.toBitVec)).trans ?_
    simp [Memory.write8, Ne.symm (free b.1.val b.1.isLt)]

theorem word_outside {p a : Address} (m : Memory) (v : BitVec 32) (free : Apart p a 4) :
    (m.write32 a v).cells p = m.cells p := by
  simp only [Memory.write32, Memory.write8, if_neg (Ne.symm (free 0 (by decide))),
    if_neg (Ne.symm (free 1 (by decide))), if_neg (Ne.symm (free 2 (by decide))),
    if_neg (Ne.symm (free 3 (by decide)))]

theorem Apart.subspan {p a : Address} {n : Nat} (free : Apart p a n) (off len : Nat)
    (fits : off + len ≤ n) : Apart p (a + BitVec.ofNat 64 off) len := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact free (off + j) (by omega)

theorem Apart.excludes {p a : Address} {n : Nat} (free : Apart p a n) :
    ¬ Discv5.Zero.ARM64.Within a n p := by
  rintro ⟨i, hi, rfl⟩
  exact free i hi rfl

theorem idle_outside {p a : Address} (m : Memory) (v : Address) (free : Apart p a 24) :
    (idleBytes m a v).cells p = m.cells p := by
  unfold idleBytes
  refine (write64_outside _ _ _ _ (free.subspan 16 8 (by decide)).excludes).trans ?_
  refine (write64_outside _ _ _ _ (free.subspan 8 8 (by decide)).excludes).trans ?_
  exact write64_outside _ _ _ _ (Apart.excludes (fun i h => free i (by omega)))

theorem failed_outside {req : ReceiveRequest} (s : State) (process : ProcessView)
    (reply : NativeReceive req) {errno writes} (failed : reply.reply = .failed errno writes)
    {p : Address} (payload : Apart p (s.readReg64 .x1) packetCapacity)
    (sender : Apart p (s.readReg64 (.gpr 4)) senderCapacity)
    (length : Apart p (s.readReg64 (.gpr 5)) 4) (tls : Apart p process.errnoAddress 4) :
    (receiveReturn process s reply).memory.cells p = s.mem.cells p := by
  simp only [receiveReturn, failed, ordinaryReturn, Option.elim_some]
  rw [word_outside _ _ tls]
  cases reply.returnedLength with
  | none => exact (partial_outside _ _ sender).trans (partial_outside _ _ payload)
  | some size =>
    exact (word_outside _ size.toBitVec length).trans
      ((partial_outside _ _ sender).trans (partial_outside _ _ payload))

def failureMemory {req : ReceiveRequest} (s : State) (process : ProcessView)
    (reply : NativeReceive req) (errno : UInt32) :=
  idleBytes (receiveReturn process (datagramState s 8) reply).memory
    (s.readReg64 (.gpr 21)) (errno.toBitVec.zeroExtend 64)

theorem failure_frame {req : ReceiveRequest} (s : State) (process : ProcessView)
    (reply : NativeReceive req) {errno writes} (failed : reply.reply = .failed errno writes)
    {p : Address} (event : Apart p (s.readReg64 (.gpr 21)) eventCapacity)
    (sender : Apart p (s.sp + 64) senderCapacity)
    (length : Apart p (s.sp + 192) 4) (tls : Apart p process.errnoAddress 4) :
    (failureMemory s process reply errno).cells p = s.mem.cells p := by
  have header : Apart p (s.readReg64 (.gpr 21)) 24 := fun j h =>
    event j (Nat.lt_of_lt_of_le h (by decide))
  refine (idle_outside _ _ header).trans ?_
  refine (failed_outside (datagramState s 8) process reply failed
    (event.subspan 56 packetCapacity (by decide)) sender length tls).trans ?_
  exact word_outside s.mem 128 length

theorem same_word {m m' : Memory} {p : Address}
    (preserve : ∀ j < 8, m'.cells (p + BitVec.ofNat 64 j) = m.cells (p + BitVec.ofNat 64 j)) :
    m'.read64 p = m.read64 p := by
  have byte (j : Nat) (hj : j < 8) : m'.read8 (p + BitVec.ofNat 64 j) =
      m.read8 (p + BitVec.ofNat 64 j) := by
    unfold Memory.read8
    rw [preserve j hj]
  simp only [Memory.read64]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
      byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

structure SavedApart (s : State) (process : ProcessView) : Prop where
  event : ∀ j < 64, Apart (s.sp + BitVec.ofNat 64 j) (s.readReg64 (.gpr 21)) eventCapacity
  errno : ∀ j < 64, Apart (s.sp + BitVec.ofNat 64 j) process.errnoAddress 4

theorem failure_spills {req : ReceiveRequest} {s : State} {process : ProcessView}
    (distinct : SavedApart s process) (reply : NativeReceive req) {errno writes}
    (failed : reply.reply = .failed errno writes) (off : Nat) (small : off + 8 ≤ 64) :
    let p := s.sp + BitVec.ofNat 64 off
    (failureMemory s process reply errno).read64 p = s.mem.read64 p := by
  apply same_word
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : off + j < 64 := by omega
  refine failure_frame s process reply failed (distinct.event _ bound) ?_ ?_ (distinct.errno _ bound)
  all_goals
    intro k hk h
    rw [BitVec.add_assoc, BitVec.add_right_inj] at h
    have eqn := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at eqn
    unfold senderCapacity at *
    omega

structure Reloaded (s out : State) : Prop where
  live : out.status = .Running
  stack : out.sp = s.sp + 272
  status : out.readReg64 .x0 = 0
  x19 : out.readReg64 (.gpr 19) = s.mem.read64 (s.sp + 16)
  x20 : out.readReg64 (.gpr 20) = s.mem.read64 (s.sp + 24)
  x21 : out.readReg64 (.gpr 21) = s.mem.read64 (s.sp + 32)
  x22 : out.readReg64 (.gpr 22) = s.mem.read64 (s.sp + 40)
  x23 : out.readReg64 (.gpr 23) = s.mem.read64 (s.sp + 48)
  x24 : out.readReg64 (.gpr 24) = s.mem.read64 (s.sp + 56)
  fp : out.readReg64 (.gpr 29) = s.mem.read64 s.sp
  link : out.readReg64 .lr = s.mem.read64 (s.sp + 8)
  pc : out.pc = s.mem.read64 (s.sp + 8)

theorem reloaded_of_spills {s t : State} (live : t.status = .Running) (stack : t.sp = s.sp)
    (spills : ∀ off : Nat, off + 8 ≤ 64 → t.mem.read64 (s.sp + BitVec.ofNat 64 off) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 off)) :
    Reloaded s (returnState t) := by
  obtain ⟨_, sp, ok, r19, r20, r21, r22, r23, r24, fp, link, pc⟩ := return_registers t
  rw [stack] at sp r19 r20 r21 r22 r23 r24 fp link pc
  have zero := spills 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at zero
  exact ⟨live, sp, ok, r19.trans (spills 16 (by decide)), r20.trans (spills 24 (by decide)),
    r21.trans (spills 32 (by decide)), r22.trans (spills 40 (by decide)),
    r23.trans (spills 48 (by decide)), r24.trans (spills 56 (by decide)), fp.trans zero,
    link.trans (spills 8 (by decide)), pc.trans (spills 8 (by decide))⟩

theorem failure_reloaded {req : ReceiveRequest} {s : State} {process : ProcessView}
    (live : s.status = .Running) (distinct : SavedApart s process) (reply : NativeReceive req) {errno writes}
    (failed : reply.reply = .failed errno writes)
    (base : Address) (exports : String → Address) (abi lookup : ABICompletion)
    (memory : (returnedError base exports
      (atFailure base exports process (datagramState s 8) abi reply) lookup process).mem =
        failureMemory s process reply errno) :
    Reloaded s (returnedError base exports
      (atFailure base exports process (datagramState s 8) abi reply) lookup process) := by
  let v := atFailure base exports process (datagramState s 8) abi reply
  let t := idleWritten (errorOutput (resumedErrno base exports v lookup process))
  apply reloaded_of_spills (s := s) (t := t) live rfl
  intro off fit
  change t.mem = _ at memory
  rw [memory]
  exact failure_spills distinct reply failed off fit

end Discv5.ShellReceive.MacOS.ARM64
