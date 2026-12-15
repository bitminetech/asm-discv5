import Proofs.Discv5ShellReceiveMacOSArm64PairIdle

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {m n : Memory} {a : Address}

/-- A readable Darwin cleanup link has a mapped cell and no lazy-free marker.
A write can only clear that marker, and keeps the anonymous mapping bit. -/
theorem permitted_cell (read : m.canRead a 1 = true) :
    ∃ p : Perm, p.lazyFree = false ∧ m.cells a = some (some p,m.read8 a) := by
  cases eq : m.cells a with
  | none => simp [Memory.canRead,Memory.allPerm,Memory.perm,eq] at read
  | some x =>
    rcases x with ⟨_|p,b⟩
    · simp [Memory.canRead,Memory.allPerm,Memory.perm,eq] at read
    refine ⟨p,?_,by simp [Memory.read8,eq]⟩
    simp [Memory.canRead,Memory.allNoLazyFree,Memory.isLazyFree,eq] at read
    exact read.2

theorem raw_write (read : m.canRead a 1 = true) (p : Address) (b : BitVec 8) :
    (m.write8 p b).rawPerm a = m.rawPerm a := by
  obtain ⟨perm,clean,eq⟩ := permitted_cell read
  by_cases same : a = p
  · subst p
    simp [Memory.rawPerm,Memory.write8,eq,← clean]
  · simp [Memory.rawPerm,Memory.write8,same]

open Discv5.Bucket.ARM64 (write64_bytes write_bytes_preserves_read)

theorem raw_bytes (read : m.canRead a 1 = true) (p : Address) (bs : List (BitVec 8)) :
    (m.writeBytes p bs).rawPerm a = m.rawPerm a := by
  induction bs generalizing m p with
  | nil => rfl
  | cons b bs ih =>
    have next : (m.write8 p b).canRead a 1 = true := write_bytes_preserves_read _ p _ [b] 1 read
    exact (ih next (p+1)).trans (raw_write read p b)

theorem raw_quad (read : m.canRead a 1 = true) (p v : Address) :
    (m.write64 p v).rawPerm a = m.rawPerm a := by
  rw [write64_bytes]; exact raw_bytes read _ _

theorem same_raw {p : Address} (eq : n.cells p = m.cells p) : n.rawPerm p = m.rawPerm p := by
  unfold Memory.rawPerm; rw [eq]

theorem equal_cells (first : m.canRead a 1 = true) (last : n.canRead a 1 = true)
    (raw : n.rawPerm a = m.rawPerm a) (value : n.read8 a = m.read8 a) :
    n.cells a = m.cells a := by
  obtain ⟨p,_,start⟩ := permitted_cell first
  obtain ⟨q,_,stop⟩ := permitted_cell last
  simp [Memory.rawPerm,start,stop] at raw
  rw [start,stop,value,raw]

theorem link_byte (m : Memory) (p : Address) (i : Nat) (hi : i < 8) :
    (m.read64 p).extractLsb' (i*8) 8 = m.read8 (p+BitVec.ofNat 64 i) := by
  rcases datagramCases ⟨i,hi⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Memory.read64,Nat.reduceMul,BitVec.extractLsb'_append_eq_ite]
    simp

end Timer

end Discv5.ShellReceive.MacOS.ARM64
