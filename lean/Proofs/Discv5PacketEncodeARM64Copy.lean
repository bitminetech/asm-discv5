import Requirements.Discv5CopyARM64

namespace Discv5.PacketEncode.ARM64
open Discv5.Baseline
open Arm64
open Discv5.Copy.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private theorem copy_at {m u : Memory} {dst src : Addr} {n : Nat}
    (same : readBytes u dst n = readBytes m src n) :
    ∀ j < n, u.read8 (dst + BitVec.ofNat 64 j) = m.read8 (src + BitVec.ofNat 64 j) := by
  induction n generalizing dst src with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [readBytes,readBytes,List.cons.injEq] at same
    intro j hj
    cases j with
    | zero => simpa using same.1
    | succ j =>
      have step := ih same.2 j (by omega)
      rw [BitVec.add_assoc,BitVec.add_assoc] at step
      have add : (1 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j+1) := by
        rw [BitVec.add_comm,BitVec.ofNat_add]; rfl
      rw [add] at step
      exact step

structure CopyEffect (s t : State) (trace : List Observation) : Prop where
  run : Completed s t trace
  steps : trace.length = 6 * (size s / 8) + 5 * (size s % 8) + 4
  bytes : ∀ j < (size s), t.mem.read8 ((destination s) + BitVec.ofNat 64 j) =
    s.mem.read8 ((source s) + BitVec.ofNat 64 j)
  cursor : destination t = destination s + BitVec.ofNat 64 (size s)
  keep : kept t = kept s
  frame : ∀ a, ¬Within (destination s) (size s) a → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  access : ∀ event ∈ trace, Granted s event
  entry : Entry s

theorem copy_effect (proof : Equal Copy.ARM64.requirements) {s : State}
    (entry : Entry s) : ∃ t trace, CopyEffect s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have safety := proof.memorySafety
  have abi := proof.abi
  simp only [Copy.ARM64.requirements] at termination reference safety abi
  obtain ⟨t,trace,run,_,steps,_⟩ := termination s entry
  obtain ⟨cursor,bytes⟩ := reference s t trace entry run
  obtain ⟨access,frame,perm⟩ := safety s t trace entry run
  obtain ⟨_,keep⟩ := abi s t trace entry run
  exact ⟨t,trace,run,steps,copy_at bytes,cursor,keep,frame,perm,access,entry⟩

end Discv5.PacketEncode.ARM64
