import ImportedProofs.Discv5ENRDecode.X86Copied
import ImportedProofs.Discv5ENRDecode.X86LoadResult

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


open Crypto.X86_64 (Event)

inductive ScanEvent
  | scalar (op : Event)
  | load (start : Val) (op : Discv5.LoadBE.X86_64.Access)
  | copy (op : Discv5.Copy.X86_64.Observation)

def callEvents (base sp : Val) (layout : LinkLayout) (e : Edge) : List Event :=
  [(base + BitVec.ofNat 64 e.offset, e.branch layout, [⟨true, sp - 8#64, 8⟩])]

variable {base src dst sp : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {e : Edge} {n : Nat}

theorem edge_events (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset) :
    edgeTrace e layout t = callEvents base (localBase s) layout e := by
  rw [edgeTrace, pc, r.stack]; rfl

namespace LoadTrace

open Discv5.LoadBE.X86_64 (Access)

def Represents (base sp src : Val) (layout : LinkLayout) (e : Edge) (n : Nat) (ops : List Access) : Prop :=
  ∃ a t u, Loaded base layout a e t u n ops ∧ t.regs.get .rsp = sp ∧ t.regs.get .rdi = src

/-- Select a representative trace among completed executions with these public
    arguments. The equality proof below uses the registered callee theorem. -/
noncomputable def canonical (base sp src : Val) (layout : LinkLayout) (e : Edge) (n : Nat) :=
  Classical.epsilon (Represents base sp src layout e n)

theorem unique {base sp src : Val} {layout : LinkLayout} {a : Authority} {t u : Cpu}
    {e : Edge} {n : Nat} {ops : List Access} (run : Discv5.ENRDecode.X86_64.Loaded base layout a e t u n ops)
    (stack : t.regs.get .rsp = sp) (ptr : t.regs.get .rdi = src) :
    ops = canonical base sp src layout e n := by
  have ex : ∃ events, Represents base sp src layout e n events := ⟨ops, a, t, u, run, stack, ptr⟩
  obtain ⟨b, v, w, other, sp', ptr'⟩ := Classical.epsilon_spec ex
  refine _root_.X86_64.discv5_load_be.equal.publicTrace _ _ _ _ _ _ _ _ _ run.entry other.entry ?_ run.run other.run
  exact ⟨rfl, ptr.trans ptr'.symm, congrArg (fun x : Val => x - 8#64) (stack.trans sp'.symm),
    (e.link base layout t).trans (e.link base layout v).symm⟩

end LoadTrace

namespace CopyTrace

open Discv5.Copy.X86_64

def Represents (base sp src dst : Val) (layout : LinkLayout) (e : Edge) (n : Nat)
    (ops : List Observation) : Prop :=
  ∃ a t u, Copied base layout a e t u src dst n ops ∧ t.regs.get .rsp = sp ∧
    t.regs.get .rdi = dst ∧ t.regs.get .rsi = src ∧ (t.regs.get .rdx).toNat = n

noncomputable def canonical (base sp src dst : Val) (layout : LinkLayout) (e : Edge) (n : Nat) :=
  Classical.epsilon (Represents base sp src dst layout e n)

theorem unique {ops : List Observation} (run : Copied base layout a e t u src dst n ops)
    (stack : t.regs.get .rsp = sp) (toPtr : t.regs.get .rdi = dst) (fromPtr : t.regs.get .rsi = src)
    (count : (t.regs.get .rdx).toNat = n) :
    ops = canonical base sp src dst layout e n := by
  have ex : ∃ events, Represents base sp src dst layout e n events :=
    ⟨ops, a, t, u, run, stack, toPtr, fromPtr, count⟩
  obtain ⟨b, v, w, other, sp', dst', src', count'⟩ := Classical.epsilon_spec ex
  have same : PublicEq (e.enter layout base t) (e.enter layout base v) :=
    ⟨rfl, toPtr.trans dst'.symm, fromPtr.trans src'.symm, BitVec.toNat_inj.mp (count.trans count'.symm),
      congrArg (fun x : Val => x - 8#64) (stack.trans sp'.symm),
      (e.link base layout t).trans (e.link base layout v).symm⟩
  exact (_root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ run.entry other.entry same run.run other.run).1

end CopyTrace

def seenLoad (base : Val) (layout : LinkLayout) (e : Edge) (t : Cpu)
    (ops : List Discv5.LoadBE.X86_64.Access) :=
  (edgeTrace e layout t).map ScanEvent.scalar ++ ops.map (ScanEvent.load (e.enter layout base t).rip)

noncomputable def loadEvents (base sp ptr : Val) (layout : LinkLayout) (e : Edge) (n : Nat) :=
  (callEvents base sp layout e).map ScanEvent.scalar ++
    (LoadTrace.canonical base sp ptr layout e n).map (ScanEvent.load (base + BitVec.ofInt 64 (e.destinationOffset layout)))

theorem Loaded.events {ops : List Discv5.LoadBE.X86_64.Access} (run : Loaded base layout a e t u n ops)
    (r : ParseRegisters s t) (pc : t.rip = base + BitVec.ofNat 64 e.offset) (ptr : t.regs.get .rdi = src) :
    seenLoad base layout e t ops = loadEvents base (localBase s) src layout e n := by
  have stack : t.regs.get .rsp = localBase s := r.stack
  rw [seenLoad, loadEvents, edge_events r pc, LoadTrace.unique run stack ptr]; rfl

def seenCopy (layout : LinkLayout) (e : Edge) (t : Cpu) (ops : List Discv5.Copy.X86_64.Observation) :=
  (edgeTrace e layout t).map ScanEvent.scalar ++ ops.map ScanEvent.copy

noncomputable def copyEvents (base sp src dst : Val) (layout : LinkLayout) (e : Edge) (n : Nat) :=
  (callEvents base sp layout e).map ScanEvent.scalar ++
    (CopyTrace.canonical base sp src dst layout e n).map ScanEvent.copy

theorem Copied.events {ops : List Discv5.Copy.X86_64.Observation} (run : Copied base layout a e t u src dst n ops)
    (r : ParseRegisters s t) (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (toPtr : t.regs.get .rdi = dst) (fromPtr : t.regs.get .rsi = src) (count : (t.regs.get .rdx).toNat = n) :
    seenCopy layout e t ops = copyEvents base (localBase s) src dst layout e n := by
  have stack : t.regs.get .rsp = localBase s := r.stack
  rw [seenCopy, copyEvents, edge_events r pc, CopyTrace.unique run stack toPtr fromPtr count]


end Discv5.ENRDecode.X86_64
