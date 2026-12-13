import Proofs.Discv5IDVerifyX86Call
import Equal.Discv5CopyX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

inductive Piece where
  | domain | challenge | ephemeral | destination

def Piece.edge : Piece → Edge
  | .domain => .domain
  | .challenge => .challenge
  | .ephemeral => .ephemeral
  | .destination => .destination

def Piece.next (part : Piece) (base : Val) : Val :=
  base + BitVec.ofNat 64 (part.edge.offset + 5)

def copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants where
  executable := a.executable
  readable := a.readable
  writable := a.writable

theorem Piece.return_slot (part : Piece) (layout : LinkLayout) (base : Val) (s : Cpu) :
    Discv5.Copy.X86_64.continuation (part.edge.enter layout base s) = part.next base := by
  simp only [Discv5.Copy.X86_64.continuation, Edge.enter, Piece.next]
  exact read_write_word _ _ _

structure CopyResult (part : Piece) (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = part.next base
  stack : out.regs.rsp = s.regs.rsp
  endPointer : out.regs.rax = s.regs.rdi + s.regs.rdx
  retained : Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept s
  copied : Discv5.Copy.X86_64.readBytes out.mem s.regs.rdi s.regs.rdx.toNat =
    Discv5.Copy.X86_64.readBytes s.mem s.regs.rsi s.regs.rdx.toNat
  live : out.ms = none
  forward : out.flags.df = false

open Discv5.Copy.X86_64 (Entry Completed Granted readBytes kept)

private theorem readBytes_congr_at (a b : Mem) (p : Val) (n : Nat)
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    readBytes a p n = readBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    congr 1
    · simpa using same 0 (by omega)
    · apply ih
      intro i hi
      simp only [BitVec.add_assoc]
      simpa only [BitVec.ofNat_add] using same (1 + i) (by omega)

theorem Piece.copy {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu} (part : Piece)
    (pc : s.rip = base + BitVec.ofNat 64 part.edge.offset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (spill : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p)
    (target : canonical (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) = true)
    (sourceApart : ∀ i < s.regs.rdx.toNat, ∀ j < 8,
      s.regs.rsi + BitVec.ofNat 64 i ≠ (s.regs.rsp - 8#64) + BitVec.ofNat 64 j)
    (admitted : Entry (copyGrants a) (part.edge.enter layout base s)) :
    let child := part.edge.enter layout base s
    ∃ out trace,
      LinkedReplay (family base layout) a s
        [(s.rip, part.edge.branch layout, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] child ∧
      Completed child out trace ∧ CopyResult part base s out ∧
      trace.length = s.regs.rdx.toNat + 4 ∧
      (∀ e ∈ trace, Granted (copyGrants a) child e) ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination child).Contains q → out.mem.read q = child.mem.read q) := by
  let child := part.edge.enter layout base s
  have bridge := part.edge.replay pc live image code spill target
  have proven := X86_64.discv5_copy.equal
  obtain ⟨⟨out, trace, completed, returned, length⟩, _, _⟩ :=
    proven.termination (copyGrants a) child admitted
  obtain ⟨bytes, endPointer⟩ := proven.reference _ child out trace admitted completed
  obtain ⟨preserved, stack, resume⟩ := proven.abi _ child out trace admitted completed
  obtain ⟨grants, frame⟩ := proven.memorySafety _ child out trace admitted completed
  have keep : kept child = kept s := by rfl
  have source : readBytes child.mem s.regs.rsi s.regs.rdx.toNat = readBytes s.mem s.regs.rsi s.regs.rdx.toNat := by
    apply readBytes_congr_at
    intro i inside
    change (s.mem.writeSize .q _ _).read _ = _
    rw [Mem.writeSize, writeN_outside]
    exact sourceApart i inside
  have wrote := bytes.trans source
  have restored : out.regs.rsp = s.regs.rsp := by
    rw [stack]
    change s.regs.get .rsp - 8#64 + 8#64 = s.regs.rsp
    exact BitVec.sub_add_cancel _ _
  exact ⟨out, trace, bridge, completed,
    ⟨resume.trans (part.return_slot layout base s), restored, endPointer, preserved.trans keep, wrote, returned, completed.1.forward admitted.dfClear⟩,
    length, grants, frame⟩

end Discv5.IDVerify.X86_64
