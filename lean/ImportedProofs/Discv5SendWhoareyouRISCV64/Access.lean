import ImportedProofs.Discv5SendWhoareyouRISCV64.Execution

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

variable {plan : Schedule g} {k : RegisterMachine}

open Crypto.AES128CTR.RISCV64 (constantRegion codeBytes)
open Crypto.ARM64.Imported (allPerm_true_iff)

def LinkedText (g : Program) (a : Addr) : Prop :=
  (∃ i < byteLength g.binary.chunks + 2, a = g.base + BitVec.ofNat 64 i) ∨
  codeBytes (Callee.ctr.target g.binary g.base) a ∨
  TextLoan (Callee.sendPacket.target g.binary g.base) a

def Readable (g : Program) (s : CPU) (actual : Nat) (a : Addr) : Prop :=
  Writable s actual a ∨ (challengeSlot s).Contains a ∨
    (constantRegion (Callee.ctr.target g.binary g.base)).Contains a ∨ LinkedText g a

/-- The virtual permission map represents just the memory lent to this
    call. Linux may map other memory outside that projection. -/
structure Loan (g : Program) (s : CPU) (actual : Nat) : Prop where
  fetch : ∀ a, (s.mem.perm a).x = true → LinkedText g a
  read : ∀ a, (s.mem.perm a).r = true → Readable g s actual a
  write : ∀ a, ((s.mem.perm a).w && !(s.mem.perm a).x) = true → Writable s actual a
  separated : ∀ a, (challengeSlot s).Contains a →
    ¬writablePhysical g.layout s actual (g.layout.backing a)

def Authorized (g : Program) (s : CPU) (actual : Nat) (a : Access) : Prop :=
  match a with
  | .fetch _ _ => a.Within (LinkedText g)
  | .read _ _ => a.Within (Readable g s actual)
  | .write _ _ => a.Within (Writable s actual)

def SafeTrace (g : Program) (s : CPU) (actual : Nat) (tr : List (List Access)) : Prop :=
  ∀ step ∈ tr, ∀ event ∈ step, Authorized g s actual event

theorem allowed_access (loan : Loan g s actual) (rights : SamePermission s t)
    (a : Access) (allowed : a.permitted t.mem = true) : Authorized g s actual a := by
  cases a with
  | fetch addr width =>
    have ok := (Bool.and_eq_true_iff.mp allowed).2
    intro i hit
    apply loan.fetch
    rw [rights _]
    exact (allPerm_true_iff _ (·.x) addr width).mp ok i hit
  | read addr w =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2).1
    intro i hit
    apply loan.read
    rw [rights _]
    exact (allPerm_true_iff _ (·.r) addr w.bytes).mp ok i hit
  | write addr w =>
    have ok := (Bool.and_eq_true_iff.mp allowed).2
    intro i hit
    apply loan.write
    rw [rights _]
    exact (allPerm_true_iff _ (fun p => p.w && !p.x) addr w.bytes).mp ok i hit

theorem ObservedPath.safe {peers ops events}
    (path : ObservedPath g.layout g.place.ordinary s m peers ops n events)
    (loan : Loan g s actual) : SafeTrace g s actual events := by
  induction path with
  | nil => intro e hit; cases hit
  | cons _ _ _ _ rights grants _ _ _ _ ih =>
    intro e hit a member
    rcases List.mem_cons.mp hit with rfl | rest
    · exact allowed_access loan rights a (List.all_eq_true.mp grants a member)
    · exact ih e rest a member

theorem LocalSteps.safe {f tr} (path : LocalSteps plan s f m n tr) (loan : Loan g s actual) :
    SafeTrace g s actual tr := by
  obtain ⟨_, native⟩ := path
  exact native.safe loan

def SafeJump (g : Program) (call : Callee) : Prop :=
  (Access.fetch (g.base + BitVec.ofNat 64 call.site) 4).Within (LinkedText g)

theorem Branch.safe {call} (path : Branch plan s call m n) (loan : Loan g s actual) :
    SafeJump g call := by
  obtain ⟨_, jump⟩ := path
  exact ObservedPath.safe jump loan _ List.mem_cons_self _ List.mem_cons_self

def SafeCopy (g : Program) (s : CPU) (seg : CopySegment)
    (events : List Discv5.Copy.RISCV64.Access) : Prop :=
  (∀ e ∈ events, ∀ granule ∈ e.granules, Discv5.RISCV64.LinuxRAM.Span
    (Discv5.Copy.RISCV64.codeRegion (seg.callee.target g.binary g.base)) granule.1 granule.2) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.read, (seg.source s).Contains a) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.write, (seg.target s).Contains a)

theorem CopyPath.safe {seg trace} (path : CopyPath plan s seg m n trace) :
    SafeCopy g s seg trace := by
  obtain ⟨_, _, _, entry, _, input, output, call, _⟩ := path
  obtain ⟨fetch, read, write, _⟩ := RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry call
  rw [input] at read
  rw [output] at write
  exact ⟨fun e h a ha => (fetch e h a ha).1, fun a h => (read a h).1, fun a h => (write a h).1⟩

end Discv5.SendWhoareyou.RISCV64
