import ImportedProofs.Discv5ENRDecode.X86Overlay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Fetch := Val → Cpu → Option Instr

/-- Each observed instruction is fetched, observed and executed after the
    peer's update for that tick. The continuation itself is never executed. -/
inductive LeafSchedule {α : Type} (fetch : Fetch) (observe : Instr → Cpu → α)
    {scope : BorrowScope} (env : Environment scope) (base : Val) :
    Nat → Cpu → List α → Cpu → Prop where
  | done (tick s) : LeafSchedule fetch observe env base tick s [] s
  | step {tick s out i tail} (live : s.ms = none)
      (fetched : fetch base {s with mem := env.memory tick s} = some i)
      (rest : LeafSchedule fetch observe env base (tick + 1)
        (X86.step i {s with mem := env.memory tick s}) tail out) :
      LeafSchedule fetch observe env base tick s
        (observe i {s with mem := env.memory tick s} :: tail) out

variable {α : Type} {fetch : Fetch} {observe : Instr → Cpu → α}
    {scope : BorrowScope} {env : Environment scope} {base : Val} {s out : Cpu}
    {i : Instr} {tail : List α}

def LiftLeaf (fetch : Fetch) (observe : Instr → Cpu → α) {scope : BorrowScope}
    (env : Environment scope) (base : Val) (s : Cpu) (trace : List α) (out : Cpu) :=
  ∀ tick actual, KeepsBorrowed scope s.mem.read (Mem.read actual) →
    ∃ last : Mem, LeafSchedule fetch observe env base tick {s with mem := actual} trace {out with mem := last} ∧
      KeepsBorrowed scope out.mem.read last.read

theorem LiftLeaf.done : LiftLeaf fetch observe env base s [] s :=
  fun _ actual agree => ⟨actual, .done _ _, agree⟩

theorem LiftLeaf.step (live : s.ms = none) (fetched : fetch base s = some i)
    (image : ∀ m : Mem, KeepsBorrowed scope s.mem.read m.read → fetch base {s with mem := m} = fetch base s)
    (seen : ∀ m, observe i {s with mem := m} = observe i s)
    (effect : ∀ m : Mem, KeepsBorrowed scope s.mem.read m.read →
      Matched scope (X86.step i s) (X86.step i {s with mem := m}))
    (ih : LiftLeaf fetch observe env base (X86.step i s) tail out) :
    LiftLeaf fetch observe env base s (observe i s :: tail) out := by
  intro tick actual agree
  let current := {s with mem := actual}
  let before := env.memory tick current
  have kept : KeepsBorrowed scope s.mem.read before.read :=
    fun p held => (env.keeps tick current p held).trans (agree p held)
  obtain ⟨cpu, memory⟩ := effect before kept
  obtain ⟨last, run, preserved⟩ := ih (tick + 1) (X86.step i {s with mem := before}).mem memory
  refine ⟨last, ?_, preserved⟩
  rw [← seen before]
  exact LeafSchedule.step (s := current) live ((image before kept).trans fetched) (by rwa [cpu])

end Discv5.ENRDecode.X86_64
