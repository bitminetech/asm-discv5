import ImportedProofs.Discv5OnHandshake.X86_64RecordAtom
import ImportedProofs.Discv5OnHandshake.X86_64RecordTargets

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

/-- Identify an operation from the current machine, independently of
the decomposition of the decoder execution into stages. -/
def operation (layout : LinkLayout) (delta : Val) (copy : Bool) : Operation :=
  if delta.toNat < 1178 then .wrapper
  else if copy then .copy
  else if delta = BitVec.ofInt 64 (-944) then .clear
  else if delta = BitVec.ofInt 64 (rlpOffset layout) then .parse
  else if delta = BitVec.ofInt 64 (-816) then .load
  else if delta = BitVec.ofInt 64 (-752) then .header
  else if delta = BitVec.ofInt 64 (-464) then .hash
  else if delta = BitVec.ofInt 64 (decompressOffset layout) then .point
  else .verify

inductive FirstPath (base : Val) (layout : LinkLayout) (initial : Cpu) : Cpu → Nat → Cpu → Prop
  | nil (s) : FirstPath base layout initial s 0 s
  | next {s t u n m} (before : s.rip ≠ returnPC initial)
      (run : Atom base layout initial s (operation layout (s.rip - base) (prefixCopy s)) n t)
      (rest : FirstPath base layout initial t m u) :
      FirstPath base layout initial s (n + m) u

variable {initial : Cpu}

theorem FirstPath.unique (left : FirstPath base layout initial s n t)
    (right : FirstPath base layout initial s m u)
    (one : t.rip = returnPC initial) (two : u.rip = returnPC initial) :
    n = m ∧ t = u := by
  induction left generalizing m u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | next before => exact (before one).elim
  | next before run _ ih =>
    cases right with
    | nil => exact (before two).elim
    | next _ alt rest =>
      obtain ⟨rfl,rfl⟩ := run.unique alt
      obtain ⟨rfl,rfl⟩ := ih rest one two
      exact ⟨rfl,rfl⟩

theorem FirstPath.append (first : FirstPath base layout initial s n t)
    (last : FirstPath base layout initial t m u) : FirstPath base layout initial s (n + m) u := by
  induction first with
  | nil => rwa [Nat.zero_add]
  | next before run _ ih => rw [Nat.add_assoc]; exact .next before run (ih last)

variable {sha keccak : Val}

theorem FirstPath.wrapper
    (outside : ExternalPC base layout a sha keccak (returnPC initial))
    (path : LinkedReplay (family base layout) a s xs t) :
    FirstPath base layout initial s xs.length t := by
  induction path with
  | nil => exact .nil _
  | @step s t r instr events data live found form seen access rest ih =>
    have head := LinkedReplay.step (family := family base layout) (r := r)
      live found form seen access (.nil _)
    have before : s.rip ≠ returnPC initial := outside.wrapper.avoids head _ List.mem_cons_self
    have fetched : fetch decodeChunk (chunks layout) base s = some instr := found
    rw [List.length_cons, Nat.add_comm]
    refine .next before ?_ ih
    rw [operation,if_pos (wrapper_range fetched)]
    exact .wrapper fetched

theorem FirstPath.child {edge : Edge} {op : Operation} {flag : Bool}
    (outside : ExternalPC base layout a sha keccak (returnPC initial))
    (pc : s.rip = base + BitVec.ofInt 64 (edge.destinationOffset layout))
    (bytes : prefixCopy s = flag)
    (tag : operation layout (BitVec.ofInt 64 (edge.destinationOffset layout)) flag = op)
    (run : Atom base layout initial s op n t) :
    FirstPath base layout initial s n t := by
  have before : s.rip ≠ returnPC initial := by
    intro bad
    have h := outside.copy edge
    rw [← bad,pc,BitVec.sub_self] at h
    exact h (by decide)
  have atOp : operation layout (s.rip - base) (prefixCopy s) = op := by
    rw [pc,bytes,BitVec.add_comm base,BitVec.add_sub_cancel]
    exact tag
  simpa only [Nat.add_zero] using FirstPath.next before (atOp.symm ▸ run :
    Atom base layout initial s (operation layout (s.rip - base) (prefixCopy s)) n t) (.nil _)

end Discv5.ENRDecode.X86_64
